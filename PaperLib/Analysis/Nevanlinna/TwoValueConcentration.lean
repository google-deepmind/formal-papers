module

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.Defs
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two-Value Concentration and Uniform Radial-Band Counting (Clunie's Lemma)

This module proves an explicit two-value Nevanlinna estimate for transcendental entire functions
together with the resulting concentration bound for values of small unintegrated counting function
and Clunie's uniform radial-band lower bound on `unintegratedCounting`:

1. **Two-point `posLog` separation inequality** (`ValueDistribution.posLog_inv_sub_add_le`):
   an explicit pointwise bound for `posLog ‖(w - ω₁)⁻¹‖ + posLog ‖(w - ω₂)⁻¹‖` in terms of
   `posLog ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖` and `2 * posLog (2 / ‖ω₁ - ω₂‖) + log 2`.
2. **Explicit two-value Nevanlinna bound**
   (`ValueDistribution.characteristic_le_two_value_explicit`): an explicit two-radius (`1 ≤ r < R`)
   upper bound for `characteristic g ⊤ r` in terms of the two counting functions
   `logCounting (fun z ↦ (g z - ωᵢ)⁻¹) ⊤ r`, the separation term `2 * posLog (2 / ‖ω₁ - ω₂‖)`,
   and explicit logarithmic-derivative error terms.
3. **Two-value concentration bound**
   (`ValueDistribution.norm_sub_le_exp_neg_quarter_characteristic`): outside the Borel growth
   exceptional set, any two targets `ω₁, ω₂` in the annulus `R₀ ≤ ‖ω‖ ≤ r ^ 4` with
   `unintegratedCounting (fun z ↦ (g z - ωᵢ)⁻¹) r ≤ K` satisfy
   `‖ω₁ - ω₂‖ ≤ 2 * Real.exp (-(characteristic g ⊤ r) / 4)`.
4. **Clunie's uniform radial-band counting theorem**
   (`ValueDistribution.exists_clunie_band_of_isTranscendentalEntire`): for every transcendental
   entire function `g : ℂ → ℂ` and every threshold `K : ℝ`, there exist `R₀ > 0` and a strictly
   increasing unbounded sequence `R : ℕ → ℝ` with `R₀ ≤ R n` such that every `r ∈ [R n, (R n)^2]`
   and every `ω ∈ ℂ` with `R₀ ≤ ‖ω‖ ≤ r` satisfy `K < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r`.

All theorems are proved under standard Lean axioms.

## Main declarations

* `ValueDistribution.posLog_inv_sub_add_le`
* `ValueDistribution.characteristic_le_two_value_explicit`
* `ValueDistribution.norm_sub_le_exp_neg_quarter_characteristic`
* `ValueDistribution.exists_clunie_band_of_isTranscendentalEntire`
-/

open Filter MeasureTheory Metric Real Set Topology
open PaperLib.ValueDistribution

namespace ValueDistribution

public section

/-! ### Section 1: Pointwise two-point `posLog` separation -/

private lemma posLog_mono_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    posLog x ≤ posLog y :=
  posLog_le_posLog (by linarith) hxy

private lemma posLog_eq_log_of_one_le {x : ℝ} (hx : 1 ≤ x) : posLog x = log x :=
  posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hx)

private lemma posLog_eq_zero_of_nonneg_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    posLog x = 0 := by
  simp [posLog_def, log_nonpos hx0 hx1]

private lemma posLog_inv_sub_add_le_aux {w ω₁ ω₂ : ℂ} (hω : ω₁ ≠ ω₂) (hw₁ : w ≠ ω₁)
    (hw₂ : w ≠ ω₂) (hclose : ‖w - ω₁‖ ≤ ‖ω₁ - ω₂‖ / 2) :
    posLog ‖(w - ω₁)⁻¹‖ + posLog ‖(w - ω₂)⁻¹‖ ≤
      posLog ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ + 2 * posLog (2 / ‖ω₁ - ω₂‖) + log 2 := by
  have hd_pos : 0 < ‖ω₁ - ω₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω)
  have hw₁_pos : 0 < ‖w - ω₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁)
  have hw₂_pos : 0 < ‖w - ω₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₂)
  have htri_lo : ‖ω₁ - ω₂‖ / 2 ≤ ‖w - ω₂‖ := by
    have h1 : ‖ω₁ - ω₂‖ ≤ ‖w - ω₂‖ + ‖w - ω₁‖ := by
      have heq : ω₁ - ω₂ = (w - ω₂) - (w - ω₁) := by ring
      rw [heq]
      exact norm_sub_le _ _
    linarith
  have htri_hi : ‖w - ω₂‖ ≤ (3 / 2 : ℝ) * ‖ω₁ - ω₂‖ := by
    have h1 : ‖w - ω₂‖ ≤ ‖w - ω₁‖ + ‖ω₁ - ω₂‖ := by
      have heq : w - ω₂ = (w - ω₁) + (ω₁ - ω₂) := by ring
      rw [heq]
      exact norm_add_le _ _
    linarith
  have hdiff_eq : (w - ω₁)⁻¹ - (w - ω₂)⁻¹ = (ω₁ - ω₂) / ((w - ω₁) * (w - ω₂)) := by
    have h1 : w - ω₁ ≠ 0 := sub_ne_zero.mpr hw₁
    have h2 : w - ω₂ ≠ 0 := sub_ne_zero.mpr hw₂
    field_simp [h1, h2]
    ring
  have hnorm_diff : ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ = ‖ω₁ - ω₂‖ / (‖w - ω₁‖ * ‖w - ω₂‖) := by
    rw [hdiff_eq, norm_div, norm_mul]
  have hinv₁_le : ‖(w - ω₁)⁻¹‖ ≤ 2 * ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ := by
    rw [hnorm_diff, norm_inv]
    have hmul : ‖w - ω₂‖ ≤ 2 * ‖ω₁ - ω₂‖ := by linarith
    have hprod : 0 < ‖w - ω₁‖ * ‖w - ω₂‖ := mul_pos hw₁_pos hw₂_pos
    rw [inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ hw₁_pos hprod]
    nlinarith
  have hterm₁ : posLog ‖(w - ω₁)⁻¹‖ ≤ posLog ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ + log 2 := by
    calc posLog ‖(w - ω₁)⁻¹‖
        ≤ posLog (2 * ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖) :=
          posLog_mono_of_nonneg (norm_nonneg _) hinv₁_le
      _ ≤ posLog 2 + posLog ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ := posLog_mul
      _ = posLog ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ + log 2 := by
          rw [posLog_eq_log_of_one_le (by norm_num : (1 : ℝ) ≤ 2), add_comm]
  have hinv₂_le : ‖(w - ω₂)⁻¹‖ ≤ 2 / ‖ω₁ - ω₂‖ := by
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hw₂_pos hd_pos]
    linarith
  have hterm₂ : posLog ‖(w - ω₂)⁻¹‖ ≤ posLog (2 / ‖ω₁ - ω₂‖) :=
    posLog_mono_of_nonneg (norm_nonneg _) hinv₂_le
  have hpos₂ : 0 ≤ posLog (2 / ‖ω₁ - ω₂‖) := posLog_nonneg
  linarith

/-- **Two-point `posLog` separation inequality**: for distinct complex numbers `ω₁ ≠ ω₂` and any
`w : ℂ`, `posLog ‖(w - ω₁)⁻¹‖ + posLog ‖(w - ω₂)⁻¹‖` is bounded above by
`posLog ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ + 2 * posLog (2 / ‖ω₁ - ω₂‖) + log 2`. -/
theorem posLog_inv_sub_add_le (w : ℂ) {ω₁ ω₂ : ℂ} (hω : ω₁ ≠ ω₂) :
    Real.posLog ‖(w - ω₁)⁻¹‖ + Real.posLog ‖(w - ω₂)⁻¹‖ ≤
      Real.posLog ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ + 2 * Real.posLog (2 / ‖ω₁ - ω₂‖) + Real.log 2 := by
  have hd_pos : 0 < ‖ω₁ - ω₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω)
  have hlog2_nn : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hpl_diff_nn : 0 ≤ posLog ‖(w - ω₁)⁻¹ - (w - ω₂)⁻¹‖ := posLog_nonneg
  have hpl_d_nn : 0 ≤ posLog (2 / ‖ω₁ - ω₂‖) := posLog_nonneg
  by_cases hw₁ : w = ω₁
  · subst hw₁
    have hle : ‖(w - ω₂)⁻¹‖ ≤ 2 / ‖w - ω₂‖ := by
      rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hd_pos hd_pos]; linarith
    have h1 : posLog ‖(w - ω₂)⁻¹‖ ≤ posLog (2 / ‖w - ω₂‖) :=
      posLog_mono_of_nonneg (norm_nonneg _) hle
    simp only [sub_self, inv_zero, norm_zero, posLog_zero, zero_add]
    have hnn : 0 ≤ posLog ‖(0 : ℂ) - (w - ω₂)⁻¹‖ := posLog_nonneg
    linarith
  by_cases hw₂ : w = ω₂
  · subst hw₂
    have hnorm_symm : ‖w - ω₁‖ = ‖ω₁ - w‖ := norm_sub_rev w ω₁
    have hle : ‖(w - ω₁)⁻¹‖ ≤ 2 / ‖ω₁ - w‖ := by
      rw [norm_inv, hnorm_symm, inv_eq_one_div, div_le_div_iff₀ hd_pos hd_pos]; linarith
    have h1 : posLog ‖(w - ω₁)⁻¹‖ ≤ posLog (2 / ‖ω₁ - w‖) :=
      posLog_mono_of_nonneg (norm_nonneg _) hle
    simp only [sub_self, inv_zero, norm_zero, posLog_zero, add_zero]
    have hnn : 0 ≤ posLog ‖(w - ω₁)⁻¹ - 0‖ := posLog_nonneg
    linarith
  by_cases h1 : ‖w - ω₁‖ ≤ ‖ω₁ - ω₂‖ / 2
  · exact posLog_inv_sub_add_le_aux hω hw₁ hw₂ h1
  · by_cases h2 : ‖w - ω₂‖ ≤ ‖ω₁ - ω₂‖ / 2
    · have h2' : ‖w - ω₂‖ ≤ ‖ω₂ - ω₁‖ / 2 := by rwa [norm_sub_rev ω₁ ω₂] at h2
      have hsym := posLog_inv_sub_add_le_aux hω.symm hw₂ hw₁ h2'
      rw [norm_sub_rev ω₂ ω₁, norm_sub_rev (w - ω₂)⁻¹ (w - ω₁)⁻¹] at hsym
      linarith
    · push Not at h1 h2
      have hw₁_pos : 0 < ‖w - ω₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁)
      have hw₂_pos : 0 < ‖w - ω₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₂)
      have hb₁ : ‖(w - ω₁)⁻¹‖ ≤ 2 / ‖ω₁ - ω₂‖ := by
        rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hw₁_pos hd_pos]; linarith
      have hb₂ : ‖(w - ω₂)⁻¹‖ ≤ 2 / ‖ω₁ - ω₂‖ := by
        rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hw₂_pos hd_pos]; linarith
      have hp₁ : posLog ‖(w - ω₁)⁻¹‖ ≤ posLog (2 / ‖ω₁ - ω₂‖) :=
        posLog_mono_of_nonneg (norm_nonneg _) hb₁
      have hp₂ : posLog ‖(w - ω₂)⁻¹‖ ≤ posLog (2 / ‖ω₁ - ω₂‖) :=
        posLog_mono_of_nonneg (norm_nonneg _) hb₂
      linarith

/-! ### Section 2: Explicit two-value Nevanlinna estimate -/

private lemma deriv_ne_zero_codiscrete_of_isTranscendentalEntire {g : ℂ → ℂ}
    (hg : Complex.IsTranscendentalEntire g) :
    ∀ᶠ z in codiscrete ℂ, deriv g z ≠ 0 := by
  have hdiff : Differentiable ℂ g := hg.differentiable
  have hdg : Differentiable ℂ (deriv g) := fun z ↦
    ((hdiff.analyticAt z).deriv).differentiableAt
  have hdg_mero : Meromorphic (deriv g) := fun z ↦ (hdg.analyticAt z).meromorphicAt
  have hntop : ∀ z : ℂ, meromorphicOrderAt (deriv g) z ≠ ⊤ := by
    intro z htop
    have hcod0 : deriv g =ᶠ[codiscrete ℂ] 0 :=
      hdg_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
    have hall0 : ∀ w : ℂ, deriv g w = 0 := fun w ↦ by
      have hnhds : deriv g =ᶠ[𝓝[≠] w] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod0 w
      have htend1 : Tendsto (deriv g) (𝓝[≠] w) (𝓝 (deriv g w)) :=
        hdg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have htend0 : Tendsto (deriv g) (𝓝[≠] w) (𝓝 0) :=
        tendsto_const_nhds.congr' hnhds.symm
      exact tendsto_nhds_unique htend1 htend0
    have hconst : g = (Polynomial.C (g 0)).eval := by
      ext w
      simp [is_const_of_deriv_eq_zero hdiff hall0 w 0]
    exact hg.ne_polynomial_eval (Polynomial.C (g 0)) hconst
  exact hdg_mero.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u

private lemma proximity_sub_top_le {f₁ f₂ : ℂ → ℂ} (hf₁ : Meromorphic f₁)
    (hf₂ : Meromorphic f₂) (r : ℝ) :
    proximity (fun z ↦ f₁ z - f₂ z) ⊤ r ≤ proximity f₁ ⊤ r + proximity f₂ ⊤ r + log 2 := by
  have hint_l : CircleIntegrable (fun z ↦ posLog ‖f₁ z - f₂ z‖) 0 r :=
    (hf₁.fun_sub hf₂).meromorphicOn.circleIntegrable_posLog_norm
  have hint_1 : CircleIntegrable (fun z ↦ posLog ‖f₁ z‖) 0 r :=
    hf₁.meromorphicOn.circleIntegrable_posLog_norm
  have hint_2 : CircleIntegrable (fun z ↦ posLog ‖f₂ z‖) 0 r :=
    hf₂.meromorphicOn.circleIntegrable_posLog_norm
  have hint_r : CircleIntegrable (fun z ↦ posLog ‖f₁ z‖ + posLog ‖f₂ z‖ + log 2) 0 r :=
    (hint_1.add hint_2).add (circleIntegrable_const (log 2) 0 r)
  have hpt : ∀ z ∈ sphere (0 : ℂ) |r|,
      posLog ‖f₁ z - f₂ z‖ ≤ posLog ‖f₁ z‖ + posLog ‖f₂ z‖ + log 2 := fun z _ ↦ by
    have hnorm : ‖f₁ z - f₂ z‖ ≤ ‖f₁ z‖ + ‖f₂ z‖ := norm_sub_le _ _
    have hle : posLog ‖f₁ z - f₂ z‖ ≤ posLog (‖f₁ z‖ + ‖f₂ z‖) :=
      posLog_mono_of_nonneg (norm_nonneg _) hnorm
    have hadd : posLog (‖f₁ z‖ + ‖f₂ z‖) ≤ posLog ‖f₁ z‖ + posLog ‖f₂ z‖ + log 2 := by
      have hm : ‖f₁ z‖ + ‖f₂ z‖ ≤ 2 * max ‖f₁ z‖ ‖f₂ z‖ := by
        linarith [le_max_left ‖f₁ z‖ ‖f₂ z‖, le_max_right ‖f₁ z‖ ‖f₂ z‖]
      have hmax_le : posLog (max ‖f₁ z‖ ‖f₂ z‖) ≤ max (posLog ‖f₁ z‖) (posLog ‖f₂ z‖) := by
        rcases le_total ‖f₁ z‖ ‖f₂ z‖ with h | h
        · rw [max_eq_right h]; exact le_max_right _ _
        · rw [max_eq_left h]; exact le_max_left _ _
      calc posLog (‖f₁ z‖ + ‖f₂ z‖)
          ≤ posLog (2 * max ‖f₁ z‖ ‖f₂ z‖) :=
            posLog_mono_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hm
        _ ≤ posLog 2 + posLog (max ‖f₁ z‖ ‖f₂ z‖) := posLog_mul
        _ ≤ log 2 + max (posLog ‖f₁ z‖) (posLog ‖f₂ z‖) := by
            rw [posLog_eq_log_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
            linarith
        _ ≤ posLog ‖f₁ z‖ + posLog ‖f₂ z‖ + log 2 := by
            have h1 : 0 ≤ posLog ‖f₁ z‖ := posLog_nonneg
            have h2 : 0 ≤ posLog ‖f₂ z‖ := posLog_nonneg
            rcases le_total (posLog ‖f₁ z‖) (posLog ‖f₂ z‖) with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; linarith
    exact hle.trans hadd
  have havg := circleAverage_mono hint_l hint_r hpt
  have hrhs : circleAverage (fun z ↦ posLog ‖f₁ z‖ + posLog ‖f₂ z‖ + log 2) 0 r =
      circleAverage (fun z ↦ posLog ‖f₁ z‖) 0 r + circleAverage (fun z ↦ posLog ‖f₂ z‖) 0 r +
        log 2 := by
    have h12 : CircleIntegrable (fun z ↦ posLog ‖f₁ z‖ + posLog ‖f₂ z‖) 0 r := hint_1.add hint_2
    rw [circleAverage_fun_add h12 (circleIntegrable_const (log 2) 0 r),
      circleAverage_fun_add hint_1 hint_2, circleAverage_const]
  rw [proximity_top, proximity_top, proximity_top]
  linarith

/-- **Explicit two-value Nevanlinna estimate for transcendental entire functions**: for every
transcendental entire function `g : ℂ → ℂ`, radii `1 ≤ r < R`, and distinct complex targets
`ω₁ ≠ ω₂`, `characteristic g ⊤ r` is bounded explicitly by the sum of the two logarithmic
counting functions at `ω₁, ω₂`, the separation term `2 * posLog (2 / ‖ω₁ - ω₂‖)`, and explicit
logarithmic-derivative error terms at `(r, R)`. -/
theorem characteristic_le_two_value_explicit {g : ℂ → ℂ} (hg : Complex.IsTranscendentalEntire g)
    {r R : ℝ} (hr1 : 1 ≤ r) (hrR : r < R) {ω₁ ω₂ : ℂ} (hω : ω₁ ≠ ω₂) :
    characteristic g ⊤ r ≤
      logCounting (fun z ↦ (g z - ω₁)⁻¹) ⊤ r + logCounting (fun z ↦ (g z - ω₂)⁻¹) ⊤ r +
      2 * Real.posLog (2 / ‖ω₁ - ω₂‖) +
      (Real.posLog ‖ω₁‖ + Real.posLog ‖ω₂‖) +
      (max |Real.log ‖g 0 - ω₁‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω₁) 0‖| +
       max |Real.log ‖g 0 - ω₂‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω₂) 0‖|) +
      max |Real.log ‖deriv g 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv g) 0‖| +
      4 * Real.posLog (characteristic g ⊤ R) +
      4 * Real.posLog (characteristic (fun z ↦ g z - ω₁) ⊤ R) +
      4 * Real.posLog (characteristic (fun z ↦ g z - ω₂) ⊤ R) +
      4 * Real.posLog (max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|) +
      4 * Real.posLog (max |Real.log ‖g 0 - ω₁‖|
            |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω₁) 0‖|) +
      4 * Real.posLog (max |Real.log ‖g 0 - ω₂‖|
            |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω₂) 0‖|) +
      12 * Real.log R + 18 * Real.posLog (1 / (R - r)) + 4 * Real.log 2 + 84 := by
  have hdiff : Differentiable ℂ g := hg.differentiable
  have hg_mero : Meromorphic g := fun z ↦ (hdiff.analyticAt z).meromorphicAt
  have hdg : Differentiable ℂ (deriv g) := fun z ↦
    ((hdiff.analyticAt z).deriv).differentiableAt
  have hdg_mero : Meromorphic (deriv g) := fun z ↦ (hdg.analyticAt z).meromorphicAt
  let g₁ : ℂ → ℂ := fun z ↦ g z - ω₁
  let g₂ : ℂ → ℂ := fun z ↦ g z - ω₂
  have hg₁_mero : Meromorphic g₁ := hg_mero.fun_sub (Meromorphic.const ω₁)
  have hg₂_mero : Meromorphic g₂ := hg_mero.fun_sub (Meromorphic.const ω₂)
  have hld₁_mero : Meromorphic (logDeriv g₁) := by
    have hfun : logDeriv g₁ = fun z ↦ deriv g z / g₁ z := by
      ext z
      rw [logDeriv_apply g₁ z]
      have : deriv g₁ z = deriv g z := deriv_sub_const ω₁
      rw [this]
    rw [hfun]
    exact hdg_mero.fun_div hg₁_mero
  have hld₂_mero : Meromorphic (logDeriv g₂) := by
    have hfun : logDeriv g₂ = fun z ↦ deriv g z / g₂ z := by
      ext z
      rw [logDeriv_apply g₂ z]
      have : deriv g₂ z = deriv g z := deriv_sub_const ω₂
      rw [this]
    rw [hfun]
    exact hdg_mero.fun_div hg₂_mero
  -- Step 1: First Main Theorem at `ω₁` and `ω₂`
  have hfmt : ∀ ω : ℂ, characteristic g ⊤ r ≤
      proximity (fun z ↦ (g z - ω)⁻¹) ⊤ r + logCounting (fun z ↦ (g z - ω)⁻¹) ⊤ r +
        posLog ‖ω‖ + log 2 +
        max |log ‖g 0 - ω‖| |log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω) 0‖| := fun ω ↦ by
    have hmero : Meromorphic (fun z ↦ g z - ω) := hg_mero.fun_sub (Meromorphic.const ω)
    have hsh : characteristic g ⊤ r ≤
        characteristic (fun z ↦ g z - ω) ⊤ r + (posLog ‖ω‖ + log 2) := by
      linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le
        (a₀ := ω) (r := r) hg_mero)).2]
    have hinv : characteristic (fun z ↦ g z - ω) ⊤ r ≤
        characteristic (fun z ↦ (g z - ω)⁻¹) ⊤ r +
          max |log ‖g 0 - ω‖| |log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω) 0‖| := by
      have h := (abs_le.mp (characteristic_sub_characteristic_inv_le hmero (R := r))).2
      have heq : (fun z ↦ g z - ω)⁻¹ = fun z ↦ (g z - ω)⁻¹ := rfl
      rw [heq] at h
      linarith
    have hdef : characteristic (fun z ↦ (g z - ω)⁻¹) ⊤ r =
        proximity (fun z ↦ (g z - ω)⁻¹) ⊤ r + logCounting (fun z ↦ (g z - ω)⁻¹) ⊤ r := rfl
    linarith
  have hfmt₁ := hfmt ω₁
  have hfmt₂ := hfmt ω₂
  -- Step 2: Circle-average the pointwise two-point separation inequality
  let F : ℂ → ℂ := fun z ↦ (g z - ω₁)⁻¹ - (g z - ω₂)⁻¹
  let G : ℂ → ℂ := fun z ↦ logDeriv g₁ z - logDeriv g₂ z
  have hF_mero : Meromorphic F := hg₁_mero.fun_inv.fun_sub hg₂_mero.fun_inv
  have hG_mero : Meromorphic G := hld₁_mero.fun_sub hld₂_mero
  have hsep_prox :
      proximity (fun z ↦ (g z - ω₁)⁻¹) ⊤ r + proximity (fun z ↦ (g z - ω₂)⁻¹) ⊤ r ≤
        proximity F ⊤ r + 2 * posLog (2 / ‖ω₁ - ω₂‖) + log 2 := by
    have hint₁ : CircleIntegrable (fun z ↦ posLog ‖(g z - ω₁)⁻¹‖) 0 r :=
      hg₁_mero.fun_inv.meromorphicOn.circleIntegrable_posLog_norm
    have hint₂ : CircleIntegrable (fun z ↦ posLog ‖(g z - ω₂)⁻¹‖) 0 r :=
      hg₂_mero.fun_inv.meromorphicOn.circleIntegrable_posLog_norm
    have hintF : CircleIntegrable (fun z ↦ posLog ‖F z‖) 0 r :=
      hF_mero.meromorphicOn.circleIntegrable_posLog_norm
    let c : ℝ := 2 * posLog (2 / ‖ω₁ - ω₂‖) + log 2
    have hpt : ∀ z ∈ sphere (0 : ℂ) |r|,
        posLog ‖(g z - ω₁)⁻¹‖ + posLog ‖(g z - ω₂)⁻¹‖ ≤ posLog ‖F z‖ + c := fun z _ ↦ by
      simpa [F, c, add_assoc] using posLog_inv_sub_add_le (g z) hω
    have hintL : CircleIntegrable (fun z ↦ posLog ‖(g z - ω₁)⁻¹‖ + posLog ‖(g z - ω₂)⁻¹‖) 0 r :=
      hint₁.add hint₂
    have hintR : CircleIntegrable (fun z ↦ posLog ‖F z‖ + c) 0 r :=
      hintF.add (circleIntegrable_const c 0 r)
    have havg := circleAverage_mono hintL hintR hpt
    rw [circleAverage_fun_add hint₁ hint₂,
      circleAverage_fun_add hintF (circleIntegrable_const c 0 r), circleAverage_const] at havg
    simp only [proximity_top]
    linarith
  -- Step 3: Factor `F = (deriv g)⁻¹ * G` on `codiscrete ℂ`
  have hF_fac : F =ᶠ[codiscrete ℂ] (deriv g)⁻¹ * G :=
    (deriv_ne_zero_codiscrete_of_isTranscendentalEntire hg).mono fun z hz ↦ by
      have hd₁ : deriv g₁ z = deriv g z := deriv_sub_const ω₁
      have hd₂ : deriv g₂ z = deriv g z := deriv_sub_const ω₂
      simp only [F, G, g₁, g₂, Pi.mul_apply, Pi.inv_apply, logDeriv_apply, hd₁, hd₂]
      field_simp [hz]
  have hF_prox : proximity F ⊤ r ≤ proximity (deriv g)⁻¹ ⊤ r + proximity G ⊤ r := by
    rw [proximity_congr_codiscrete hF_fac (by linarith)]
    exact proximity_mul_top_le hdg_mero.inv hG_mero r
  -- Step 4: Bound `proximity G ⊤ r`
  have hG_prox : proximity G ⊤ r ≤
      proximity (logDeriv g₁) ⊤ r + proximity (logDeriv g₂) ⊤ r + log 2 :=
    proximity_sub_top_le hld₁_mero hld₂_mero r
  -- Step 5: Bound `proximity (deriv g)⁻¹ ⊤ r` via FMT + `characteristic_deriv_le_add_proximity`
  have hdf_inv : proximity (deriv g)⁻¹ ⊤ r ≤
      characteristic g ⊤ r + proximity (logDeriv g) ⊤ r +
        max |log ‖deriv g 0‖| |log ‖meromorphicTrailingCoeffAt (deriv g) 0‖| := by
    have hinv : characteristic (deriv g)⁻¹ ⊤ r ≤ characteristic (deriv g) ⊤ r +
        max |log ‖deriv g 0‖| |log ‖meromorphicTrailingCoeffAt (deriv g) 0‖| := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hdg_mero (R := r))).1]
    have hder := characteristic_deriv_le_add_proximity_of_differentiable hdiff hr1
    have hld_eq : (fun z ↦ deriv g z / g z) = logDeriv g := by
      ext z
      exact (logDeriv_apply g z).symm
    rw [hld_eq] at hder
    have hdef : characteristic (deriv g)⁻¹ ⊤ r =
        proximity (deriv g)⁻¹ ⊤ r + logCounting (deriv g)⁻¹ ⊤ r := rfl
    have hN_nn : 0 ≤ logCounting (deriv g)⁻¹ ⊤ r := logCounting_nonneg hr1
    linarith
  -- Step 6: Apply explicit logarithmic-derivative lemma to `g`, `g₁`, `g₂`
  have hld_g := proximity_logDeriv_top_le hg_mero hr1 hrR
  have hld_g₁ := proximity_logDeriv_top_le hg₁_mero hr1 hrR
  have hld_g₂ := proximity_logDeriv_top_le hg₂_mero hr1 hrR
  dsimp only [g₁, g₂] at hld_g₁ hld_g₂ hG_prox
  linarith

/-! ### Section 3: Concentration of values with small unintegrated counting function -/

private lemma logCounting_top_one_eq_zero_of_analyticOnNhd {f : ℂ → ℂ}
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ f z) :
    logCounting f ⊤ 1 = 0 := by
  rw [logCounting_top, Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  have hcoeff : ∀ z : ℂ,
      (Function.locallyFinsuppWithin.toClosedBall (1 : ℝ) (MeromorphicOn.divisor f univ)⁻) z =
        0 := by
    intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · have hz' : z ∈ closedBall (0 : ℂ) |(1 : ℝ)| := by simpa using hz
      rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hz']
      have hpm : poleMultiplicity f z = 0 := poleMultiplicity_eq_zero_of_analyticAt (hf z hz)
      rw [poleMultiplicity_def] at hpm
      have hdiv_nn : 0 ≤ MeromorphicOn.divisor f univ z := by omega
      change max (-(MeromorphicOn.divisor f univ z)) 0 = 0
      omega
    · have hz' : z ∉ closedBall (0 : ℂ) |(1 : ℝ)| := by simpa using hz
      exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz'
  simp [hcoeff, log_one]

private lemma posLog_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posLog x ≤ x := by
  by_cases hx1 : 1 ≤ x
  · rw [posLog_eq_log_of_one_le hx1]
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hx1)]
  · push Not at hx1
    rw [posLog_eq_zero_of_nonneg_of_le_one hx hx1.le]
    exact hx

private lemma thirty_mul_posLog_le_div_six {x : ℝ} (hx : 360 ^ 2 ≤ x) :
    30 * posLog x ≤ x / 6 := by
  have hx1 : 1 ≤ x := by linarith
  have hx_nn : 0 ≤ x := by linarith
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hsq_ge : 360 ≤ √x := by
    have h : √(360 ^ 2 : ℝ) ≤ √x := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 360)] at h
  have hlog_le : log x ≤ 2 * √x := by
    have hsq_mul : √x * √x = x := Real.mul_self_sqrt hx_nn
    calc log x = log (√x * √x) := by rw [hsq_mul]
      _ = log (√x) + log (√x) := log_mul hsq_pos.ne' hsq_pos.ne'
      _ = 2 * log (√x) := by ring
      _ ≤ 2 * (√x - 1) := by linarith [log_le_sub_one_of_pos hsq_pos]
      _ ≤ 2 * √x := by linarith
  rw [posLog_eq_log_of_one_le hx1]
  have hmul : 60 * √x ≤ (√x / 6) * √x := by
    have : 60 ≤ √x / 6 := by linarith
    nlinarith
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx_nn] at hmul
  linarith

private lemma eventually_const_mul_log_le_characteristic {g : ℂ → ℂ}
    (hg : Complex.IsTranscendentalEntire g) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, c * log r ≤ characteristic g ⊤ r := by
  have ht := (isTranscendental_def g).mp hg.isTranscendental
  have hlt : ∀ᶠ r : ℝ in atTop, log r / characteristic g ⊤ r < 1 / c :=
    ht.2.2.eventually (gt_mem_nhds (one_div_pos.mpr hc))
  filter_upwards [ht.2.1, hlt] with r hTpos hdiv
  have h1 : log r < (1 / c) * characteristic g ⊤ r := (div_lt_iff₀ hTpos).mp hdiv
  have h2 : c * log r < c * ((1 / c) * characteristic g ⊤ r) :=
    mul_lt_mul_of_pos_left h1 hc
  have hc_mul : c * ((1 / c) * characteristic g ⊤ r) = characteristic g ⊤ r := by
    field_simp [hc.ne']
  linarith

/-- **Two-value concentration bound**: for a transcendental entire function `g : ℂ → ℂ`,
threshold `K : ℝ`, and `R₀ := max (Complex.maxMod g 1 + 2) 2`, there exists `r₀ ≥ R₀` such that
at every Borel-regular radius `r ≥ r₀` with `1 ≤ T(r, g)` and `T(r + 1 / T(r, g), g) ≤ 2 T(r, g)`,
any two complex values `ω₁, ω₂` with `R₀ ≤ ‖ωᵢ‖ ≤ r ^ 4` and `n(r, 1/(g - ωᵢ)) ≤ K` satisfy
`‖ω₁ - ω₂‖ ≤ 2 * exp (-T(r, g) / 4)`. -/
theorem norm_sub_le_exp_neg_quarter_characteristic
    {g : ℂ → ℂ} (hg : Complex.IsTranscendentalEntire g) (K : ℝ) :
    let R₀ : ℝ := max (Complex.maxMod g 1 + 2) 2
    ∃ r₀ : ℝ, R₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      1 ≤ characteristic g ⊤ r →
      characteristic g ⊤ (r + 1 / characteristic g ⊤ r) ≤ 2 * characteristic g ⊤ r →
      ∀ ω₁ ω₂ : ℂ,
        R₀ ≤ ‖ω₁‖ → ‖ω₁‖ ≤ r ^ 4 →
        R₀ ≤ ‖ω₂‖ → ‖ω₂‖ ≤ r ^ 4 →
        unintegratedCounting (fun z ↦ (g z - ω₁)⁻¹) r ≤ K →
        unintegratedCounting (fun z ↦ (g z - ω₂)⁻¹) r ≤ K →
        ‖ω₁ - ω₂‖ ≤ 2 * Real.exp (-(characteristic g ⊤ r) / 4) := by
  intro R₀
  have hR₀_ge2 : 2 ≤ R₀ := le_max_right _ _
  have hdiff : Differentiable ℂ g := hg.differentiable
  have hg_mero : Meromorphic g := fun z ↦ (hdiff.analyticAt z).meromorphicAt
  have ht := hg.isTranscendental
  let C₀ : ℝ :=
    max |log ‖deriv g 0‖| |log ‖meromorphicTrailingCoeffAt (deriv g) 0‖| +
      4 * posLog (max |log ‖g 0‖| |log ‖meromorphicTrailingCoeffAt g 0‖|) +
      4 * log 2 + 84
  let A : ℝ := 2 * max K 0 + 60
  have hA_pos : 0 < A := by dsimp only [A]; linarith [le_max_right K 0]
  let B : ℝ := C₀ + 26 * log 2 + 8 * log 3
  have hev_a1 := eventually_const_mul_log_le_characteristic hg 8 (by norm_num)
  have hev_a2 : ∀ᶠ r : ℝ in atTop, 2 * log 2 ≤ characteristic g ⊤ r :=
    ht.tendsto_characteristic_top_atTop.eventually (eventually_ge_atTop (2 * log 2))
  have hev_b := eventually_const_mul_log_le_characteristic hg (6 * A) (by linarith)
  have hev_c : ∀ᶠ r : ℝ in atTop, (360 ^ 2 : ℝ) ≤ characteristic g ⊤ r :=
    ht.tendsto_characteristic_top_atTop.eventually (eventually_ge_atTop (360 ^ 2))
  have hev_d : ∀ᶠ r : ℝ in atTop, 6 * B ≤ characteristic g ⊤ r :=
    ht.tendsto_characteristic_top_atTop.eventually (eventually_ge_atTop (6 * B))
  have hev_all : ∀ᶠ r : ℝ in atTop,
      R₀ ≤ r ∧
      8 * log r ≤ characteristic g ⊤ r ∧
      2 * log 2 ≤ characteristic g ⊤ r ∧
      6 * A * log r ≤ characteristic g ⊤ r ∧
      (360 ^ 2 : ℝ) ≤ characteristic g ⊤ r ∧
      6 * B ≤ characteristic g ⊤ r := by
    filter_upwards [eventually_ge_atTop R₀, hev_a1, hev_a2, hev_b, hev_c, hev_d]
      with r h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨r₀, hr₀⟩ := hev_all
  refine ⟨r₀, (hr₀ r₀ le_rfl).1, fun r hr hT1 hTreg ω₁ ω₂ hω₁_lo hω₁_hi hω₂_lo hω₂_hi
    hcnt₁ hcnt₂ ↦ ?_⟩
  by_cases hω : ω₁ = ω₂
  · subst hω; simp only [sub_self, norm_zero]; positivity
  obtain ⟨hrR₀, h8log, h2log2, h6Alog, hTsq, h6B⟩ := hr₀ r hr
  have hr2 : 2 ≤ r := hR₀_ge2.trans hrR₀
  have hr1 : 1 ≤ r := by linarith
  have hlogr_nn : 0 ≤ log r := log_nonneg hr1
  set T : ℝ := characteristic g ⊤ r
  set R : ℝ := r + 1 / T
  have hTpos : 0 < T := zero_lt_one.trans_le hT1
  have hrR : r < R := by dsimp only [R]; linarith [one_div_pos.mpr hTpos]
  have hR_le : R ≤ 2 * r := by
    have hinv_le : 1 / T ≤ 1 := div_le_one_of_le₀ hT1 hTpos.le
    dsimp only [R]; linarith
  have hlogR_le : log R ≤ log r + log 2 := by
    calc log R ≤ log (2 * r) := log_le_log (by linarith) hR_le
      _ = log 2 + log r := log_mul (by norm_num) (by linarith)
      _ = log r + log 2 := add_comm _ _
  have hRr_inv : 1 / (R - r) = T := by
    have : R - r = 1 / T := by dsimp only [R]; ring
    rw [this, one_div_one_div]
  have hTR_posLog : posLog (characteristic g ⊤ R) ≤ posLog T + log 2 := by
    calc posLog (characteristic g ⊤ R)
        ≤ posLog (2 * T) :=
          posLog_mono_of_nonneg (characteristic_nonneg (by linarith : (1 : ℝ) ≤ R)) hTreg
      _ ≤ posLog 2 + posLog T := posLog_mul
      _ = posLog T + log 2 := by
          rw [posLog_eq_log_of_one_le (by norm_num : (1 : ℝ) ≤ 2), add_comm]
  -- Helper bounds for each target `ω` in the annulus with `n(r, 1/(g - ω)) ≤ K`
  have htarget : ∀ ω : ℂ, R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r ^ 4 →
      unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r ≤ K →
      logCounting (fun z ↦ (g z - ω)⁻¹) ⊤ r ≤ max K 0 * log r ∧
      posLog ‖ω‖ ≤ 4 * log r ∧
      max |log ‖g 0 - ω‖| |log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω) 0‖| ≤
        4 * log r + log 2 ∧
      posLog (max |log ‖g 0 - ω‖|
        |log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω) 0‖|) ≤ 4 * log r + log 2 ∧
      posLog (characteristic (fun z ↦ g z - ω) ⊤ R) ≤ posLog T + log 3 := by
    intro ω hω_lo hω_hi hcnt
    have hno_zero : ∀ z ∈ closedBall (0 : ℂ) 1, 2 ≤ ‖g z - ω‖ := fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz
      have hgz : ‖g z‖ ≤ Complex.maxMod g 1 := Complex.norm_le_maxMod_of_norm_le hdiff hz
      have htri : ‖ω‖ - ‖g z‖ ≤ ‖g z - ω‖ := by
        have h1 : ‖ω‖ ≤ ‖g z‖ + ‖g z - ω‖ := by
          have hω_eq : ω = g z - (g z - ω) := by ring
          calc ‖ω‖ = ‖g z - (g z - ω)‖ := congrArg norm hω_eq
            _ ≤ ‖g z‖ + ‖g z - ω‖ := norm_sub_le _ _
        linarith
      have hR₀_m : Complex.maxMod g 1 + 2 ≤ R₀ := le_max_left _ _
      linarith
    have hN1 : logCounting (fun z ↦ (g z - ω)⁻¹) ⊤ 1 = 0 := by
      refine logCounting_top_one_eq_zero_of_analyticOnNhd fun z hz ↦ ?_
      have hne : g z - ω ≠ 0 := by
        have h2 := hno_zero z hz
        intro h0; rw [h0, norm_zero] at h2; linarith
      exact ((hdiff.analyticAt z).sub analyticAt_const).inv hne
    have hN_le : logCounting (fun z ↦ (g z - ω)⁻¹) ⊤ r ≤ max K 0 * log r := by
      have hst := logCounting_sub_le_unintegratedCounting_mul_log_div
        (fun z ↦ (g z - ω)⁻¹) zero_lt_one hr1
      rw [hN1, sub_zero, div_one] at hst
      have hK : unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r ≤ max K 0 :=
        hcnt.trans (le_max_left K 0)
      exact hst.trans (mul_le_mul_of_nonneg_right hK hlogr_nn)
    have hplω : posLog ‖ω‖ ≤ 4 * log r := by
      have hr4 : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ hr1
      calc posLog ‖ω‖ ≤ posLog (r ^ 4) := posLog_mono_of_nonneg (norm_nonneg _) hω_hi
        _ = log (r ^ 4) := posLog_eq_log_of_one_le hr4
        _ = 4 * log r := by rw [log_pow]; norm_num
    have htc : meromorphicTrailingCoeffAt (fun z ↦ g z - ω) 0 = g 0 - ω := by
      have hne : g 0 - ω ≠ 0 := by
        have h2 := hno_zero 0 (by simp)
        intro h0; rw [h0, norm_zero] at h2; linarith
      exact ((hdiff.analyticAt 0).sub analyticAt_const).meromorphicTrailingCoeffAt_of_ne_zero hne
    have hCinv : max |log ‖g 0 - ω‖| |log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω) 0‖| ≤
        4 * log r + log 2 := by
      rw [htc, max_self]
      have hlo : (1 : ℝ) ≤ ‖g 0 - ω‖ := by linarith [hno_zero 0 (by simp)]
      have hhi : ‖g 0 - ω‖ ≤ 2 * r ^ 4 := by
        have hg0 : ‖g 0‖ ≤ Complex.maxMod g 1 :=
          Complex.norm_le_maxMod_of_norm_le hdiff (by simp)
        have hR₀_m : Complex.maxMod g 1 + 2 ≤ R₀ := le_max_left _ _
        have hr_le_r4 : r ≤ r ^ 4 := by
          have : r ^ 1 ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
          simpa using this
        calc ‖g 0 - ω‖ ≤ ‖g 0‖ + ‖ω‖ := norm_sub_le _ _
          _ ≤ R₀ + r ^ 4 := by linarith
          _ ≤ r + r ^ 4 := by linarith
          _ ≤ 2 * r ^ 4 := by linarith
      rw [abs_of_nonneg (log_nonneg hlo)]
      calc log ‖g 0 - ω‖ ≤ log (2 * r ^ 4) := log_le_log (by linarith) hhi
        _ = log 2 + log (r ^ 4) := log_mul (by norm_num) (by positivity)
        _ = 4 * log r + log 2 := by rw [log_pow]; push_cast; ring
    have hplCinv : posLog (max |log ‖g 0 - ω‖|
        |log ‖meromorphicTrailingCoeffAt (fun z ↦ g z - ω) 0‖|) ≤ 4 * log r + log 2 :=
      (posLog_le_self_of_nonneg (le_max_of_le_left (abs_nonneg _))).trans hCinv
    have hTR_shift : posLog (characteristic (fun z ↦ g z - ω) ⊤ R) ≤ posLog T + log 3 := by
      have hsh : characteristic (fun z ↦ g z - ω) ⊤ R ≤
          characteristic g ⊤ R + (posLog ‖ω‖ + log 2) := by
        linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le
          (a₀ := ω) (r := R) hg_mero)).1]
      have h3T : characteristic (fun z ↦ g z - ω) ⊤ R ≤ 3 * T := by linarith
      calc posLog (characteristic (fun z ↦ g z - ω) ⊤ R)
          ≤ posLog (3 * T) :=
            posLog_mono_of_nonneg (characteristic_nonneg (by linarith : (1 : ℝ) ≤ R)) h3T
        _ ≤ posLog 3 + posLog T := posLog_mul
        _ = posLog T + log 3 := by
            rw [posLog_eq_log_of_one_le (by norm_num : (1 : ℝ) ≤ 3), add_comm]
    exact ⟨hN_le, hplω, hCinv, hplCinv, hTR_shift⟩
  obtain ⟨hN₁, hpl₁, hC₁, hplC₁, hTR₁⟩ := htarget ω₁ hω₁_lo hω₁_hi hcnt₁
  obtain ⟨hN₂, hpl₂, hC₂, hplC₂, hTR₂⟩ := htarget ω₂ hω₂_lo hω₂_hi hcnt₂
  have hmain := characteristic_le_two_value_explicit hg hr1 hrR hω
  rw [hRr_inv] at hmain
  have h30 : 30 * posLog T ≤ T / 6 := thirty_mul_posLog_le_div_six hTsq
  have hsep_ge : T / 4 ≤ posLog (2 / ‖ω₁ - ω₂‖) := by
    dsimp only [A, B, C₀] at h6Alog h6B
    linarith
  have hpos_sep : 0 < posLog (2 / ‖ω₁ - ω₂‖) := by linarith
  have hd_pos : 0 < ‖ω₁ - ω₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω)
  have hlog_eq : posLog (2 / ‖ω₁ - ω₂‖) = log (2 / ‖ω₁ - ω₂‖) := by
    by_contra hne
    have hle1 : 2 / ‖ω₁ - ω₂‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hne (posLog_eq_log_of_one_le hgt.le)
    have h0 : posLog (2 / ‖ω₁ - ω₂‖) = 0 :=
      posLog_eq_zero_of_nonneg_of_le_one (div_nonneg (by norm_num) hd_pos.le) hle1
    linarith
  rw [hlog_eq] at hsep_ge
  have hexp : exp (T / 4) ≤ 2 / ‖ω₁ - ω₂‖ := by
    calc exp (T / 4) ≤ exp (log (2 / ‖ω₁ - ω₂‖)) := exp_le_exp.mpr hsep_ge
      _ = 2 / ‖ω₁ - ω₂‖ := exp_log (div_pos two_pos hd_pos)
  have hmul : ‖ω₁ - ω₂‖ * exp (T / 4) ≤ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hd_pos).mp hexp
  have hfin : ‖ω₁ - ω₂‖ ≤ 2 * exp (-(T / 4)) := by
    have hpos_e : 0 < exp (-(T / 4)) := exp_pos _
    have h1 := mul_le_mul_of_nonneg_right hmul hpos_e.le
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h1
    exact h1
  simpa [neg_div] using hfin

/-! ### Section 4: Clunie's uniform radial-band counting theorem -/

private lemma exists_mem_Icc_notMem_of_volume_le_two {E : Set ℝ}
    (hE : volume E ≤ ENNReal.ofReal 2) (a : ℝ) :
    ∃ x ∈ Icc a (a + 3), x ∉ E := by
  by_contra hall
  push Not at hall
  have hsub : Icc a (a + 3) ⊆ E := hall
  have hvol : volume (Icc a (a + 3)) ≤ volume E := measure_mono hsub
  rw [Real.volume_Icc] at hvol
  have h3 : (a + 3) - a = 3 := by ring
  rw [h3] at hvol
  have hle : ENNReal.ofReal 3 ≤ ENNReal.ofReal 2 := hvol.trans hE
  have h32 : (3 : ℝ) ≤ 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  linarith

/-- **Clunie's uniform radial-band counting theorem**: for every transcendental entire function
`g : ℂ → ℂ` and every threshold `K : ℝ`, there exist `R₀ > 0` and a strictly increasing unbounded
sequence `R : ℕ → ℝ` with `R₀ ≤ R n` such that for every `n : ℕ`, every `r ∈ [R n, (R n) ^ 2]`,
and every `ω : ℂ` with `R₀ ≤ ‖ω‖ ≤ r`, one has
`K < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r`. -/
theorem exists_clunie_band_of_isTranscendentalEntire
    {g : ℂ → ℂ} (hg : Complex.IsTranscendentalEntire g) (K : ℝ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ R : ℕ → ℝ, StrictMono R ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, R₀ ≤ R n) ∧
      ∀ n : ℕ, ∀ r ∈ Set.Icc (R n) ((R n) ^ 2), ∀ ω : ℂ,
        R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r →
        K < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) r := by
  classical
  let R₀ : ℝ := max (Complex.maxMod g 1 + 2) 2
  have hR₀_ge2 : 2 ≤ R₀ := le_max_right _ _
  have hR₀_pos : 0 < R₀ := by linarith
  have hg_mero : Meromorphic g := fun z ↦ (hg.differentiable.analyticAt z).meromorphicAt
  obtain ⟨r₀, hr₀_R₀, hconc⟩ := norm_sub_le_exp_neg_quarter_characteristic hg K
  have ht := hg.isTranscendental
  -- Borel growth exceptional set on `[r₁, ∞)`
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp
    ((ht.tendsto_characteristic_top_atTop.eventually (eventually_ge_atTop (1 : ℝ))).and
      (eventually_ge_atTop (1 : ℝ)))
  have hT_mono : MonotoneOn (characteristic g ⊤) (Ici r₁) :=
    (characteristic_monotoneOn hg_mero).mono fun r hr ↦
      lt_of_lt_of_le zero_lt_one ((hr₁ r₁ le_rfl).2.trans hr)
  let E : Set ℝ := {r : ℝ | r₁ ≤ r ∧
    2 * characteristic g ⊤ r < characteristic g ⊤ (r + 1 / characteristic g ⊤ r)}
  have hE_vol : volume E ≤ ENNReal.ofReal 2 :=
    volume_borel_growth_le hT_mono fun r hr ↦ (hr₁ r hr).1
  obtain ⟨r₂, hr₂⟩ := Filter.eventually_atTop.mp
    (eventually_const_mul_log_le_characteristic hg 8 (by norm_num))
  -- Build a Borel-regular sequence `S : ℕ → ℝ` with `S (n + 1) ∈ [2 * S n, 2 * S n + 3] \ E`
  let r_star : ℝ := max (max r₁ r₀) (max r₂ 10)
  have hr_star_r1 : r₁ ≤ r_star := (le_max_left _ _).trans (le_max_left _ _)
  have hr_star_r0 : r₀ ≤ r_star := (le_max_right _ _).trans (le_max_left _ _)
  have hr_star_r2 : r₂ ≤ r_star := (le_max_left _ _).trans (le_max_right _ _)
  have hr_star_10 : 10 ≤ r_star := (le_max_right _ _).trans (le_max_right _ _)
  let pick (a : ℝ) : ℝ := Classical.choose (exists_mem_Icc_notMem_of_volume_le_two hE_vol a)
  have hpick_mem (a : ℝ) : pick a ∈ Icc a (a + 3) :=
    (Classical.choose_spec (exists_mem_Icc_notMem_of_volume_le_two hE_vol a)).1
  have hpick_notE (a : ℝ) : pick a ∉ E :=
    (Classical.choose_spec (exists_mem_Icc_notMem_of_volume_le_two hE_vol a)).2
  let S : ℕ → ℝ := Nat.rec (pick r_star) (fun _ prev ↦ pick (2 * prev))
  have hS0_mem : S 0 ∈ Icc r_star (r_star + 3) := hpick_mem r_star
  have hS_succ_mem (n : ℕ) : S (n + 1) ∈ Icc (2 * S n) (2 * S n + 3) := hpick_mem (2 * S n)
  have hS_notE (n : ℕ) : S n ∉ E := by
    cases n with
    | zero => exact hpick_notE r_star
    | succ k => exact hpick_notE (2 * S k)
  have hS_ge_pow (n : ℕ) : r_star * (2 : ℝ) ^ n ≤ S n := by
    induction n with
    | zero => simpa using hS0_mem.1
    | succ k ih =>
      calc r_star * (2 : ℝ) ^ (k + 1) = 2 * (r_star * (2 : ℝ) ^ k) := by ring
        _ ≤ 2 * S k := by linarith
        _ ≤ S (k + 1) := (hS_succ_mem k).1
  have hS_ge_star (n : ℕ) : r_star ≤ S n := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have : r_star * 1 ≤ r_star * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow (by linarith)
    linarith [hS_ge_pow n]
  have hS_ge10 (n : ℕ) : 10 ≤ S n := hr_star_10.trans (hS_ge_star n)
  have hS_geR₀ (n : ℕ) : R₀ ≤ S n := (hr₀_R₀.trans hr_star_r0).trans (hS_ge_star n)
  have hS_mono : StrictMono S := strictMono_nat_of_lt_succ fun n ↦ by
    have h1 := (hS_succ_mem n).1
    have h10 := hS_ge10 n
    linarith
  have hS_tendsto : Tendsto S atTop atTop := by
    refine tendsto_atTop_mono hS_ge_pow ?_
    exact Tendsto.const_mul_atTop (by linarith : 0 < r_star)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hS_T1 (n : ℕ) : 1 ≤ characteristic g ⊤ (S n) :=
    (hr₁ (S n) (hr_star_r1.trans (hS_ge_star n))).1
  have hS_reg (n : ℕ) :
      characteristic g ⊤ (S n + 1 / characteristic g ⊤ (S n)) ≤ 2 * characteristic g ⊤ (S n) := by
    by_contra hgt
    push Not at hgt
    exact hS_notE n ⟨hr_star_r1.trans (hS_ge_star n), hgt⟩
  have hS_sq_le_pow4 (n : ℕ) : (S (n + 1)) ^ 2 ≤ (S n) ^ 4 := by
    have h10 := hS_ge10 n
    have hhi : S (n + 1) ≤ 3 * S n := by linarith [(hS_succ_mem n).2]
    have h0 : 0 ≤ S (n + 1) := by linarith [hS_ge10 (n + 1)]
    have hsq9 : 9 ≤ (S n) ^ 2 := by nlinarith
    calc (S (n + 1)) ^ 2 ≤ (3 * S n) ^ 2 := by nlinarith
      _ = 9 * (S n) ^ 2 := by ring
      _ ≤ (S n) ^ 2 * (S n) ^ 2 := mul_le_mul_of_nonneg_right hsq9 (sq_nonneg _)
      _ = (S n) ^ 4 := by ring
  have hS_exp_le (n : ℕ) :
      2 * exp (-(characteristic g ⊤ (S n)) / 4) ≤ 1 / (2 : ℝ) ^ (n + 2) := by
    have h8 : 8 * log (S n) ≤ characteristic g ⊤ (S n) :=
      hr₂ (S n) (hr_star_r2.trans (hS_ge_star n))
    have hSn_pos : 0 < S n := by linarith [hS_ge10 n]
    have hexp1 : exp (-(characteristic g ⊤ (S n)) / 4) ≤ 1 / (S n) ^ 2 := by
      have hle : -(characteristic g ⊤ (S n)) / 4 ≤ -(2 * log (S n)) := by linarith
      calc exp (-(characteristic g ⊤ (S n)) / 4)
          ≤ exp (-(2 * log (S n))) := exp_le_exp.mpr hle
        _ = (exp (log (S n) + log (S n)))⁻¹ := by rw [exp_neg]; congr 2; ring
        _ = ((S n) ^ 2)⁻¹ := by rw [exp_add, exp_log hSn_pos, sq]
        _ = 1 / (S n) ^ 2 := (one_div _).symm
    have hpow_ge : (2 : ℝ) ^ (n + 3) ≤ (S n) ^ 2 := by
      have h1 : 10 * (2 : ℝ) ^ n ≤ S n := by
        have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        nlinarith [hS_ge_pow n]
      have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ (n + 3) = 8 * (2 : ℝ) ^ n := by rw [pow_add]; ring
        _ ≤ 100 * ((2 : ℝ) ^ n) ^ 2 := by nlinarith
        _ = (10 * (2 : ℝ) ^ n) ^ 2 := by ring
        _ ≤ (S n) ^ 2 := by nlinarith
    have hdiv : 2 / (S n) ^ 2 ≤ 2 / (2 : ℝ) ^ (n + 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_ge
    have hfrac : 2 / (2 : ℝ) ^ (n + 3) = 1 / (2 : ℝ) ^ (n + 2) := by
      rw [show n + 3 = (n + 2) + 1 from rfl, pow_succ]
      field_simp
    calc 2 * exp (-(characteristic g ⊤ (S n)) / 4)
        ≤ 2 * (1 / (S n) ^ 2) := mul_le_mul_of_nonneg_left hexp1 (by norm_num)
      _ = 2 / (S n) ^ 2 := by ring
      _ ≤ 2 / (2 : ℝ) ^ (n + 3) := hdiv
      _ = 1 / (2 : ℝ) ^ (n + 2) := hfrac
  -- Case split on whether good indices occur infinitely often
  let Good (n : ℕ) : Prop :=
    ∀ ω : ℂ, R₀ ≤ ‖ω‖ → ‖ω‖ ≤ (S n) ^ 2 → K < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) (S n)
  by_cases hgood : ∀ N : ℕ, ∃ n ≥ N, Good n
  · -- Case 1: infinitely many good indices
    let idx : ℕ → ℕ :=
      Nat.rec (Classical.choose (hgood 0)) (fun _ prev ↦ Classical.choose (hgood (prev + 1)))
    have hidx_good (k : ℕ) : Good (idx k) := by
      cases k with
      | zero => exact (Classical.choose_spec (hgood 0)).2
      | succ m => exact (Classical.choose_spec (hgood (idx m + 1))).2
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun m ↦ by
      have hle : idx m + 1 ≤ idx (m + 1) := (Classical.choose_spec (hgood (idx m + 1))).1
      omega
    refine ⟨R₀, hR₀_pos, S ∘ idx, hS_mono.comp hidx_mono,
      hS_tendsto.comp hidx_mono.tendsto_atTop, fun k ↦ hS_geR₀ (idx k), ?_⟩
    intro k r hr ω hω_lo hω_hi
    have hω_sq : ‖ω‖ ≤ (S (idx k)) ^ 2 := hω_hi.trans hr.2
    have hlt : K < unintegratedCounting (fun z ↦ (g z - ω)⁻¹) (S (idx k)) :=
      hidx_good k ω hω_lo hω_sq
    exact hlt.trans_le (unintegratedCounting_mono _ hr.1)
  · -- Case 2: eventually all indices are bad; bad targets cluster into a bounded disk
    push Not at hgood
    obtain ⟨N, hbad⟩ := hgood
    have hbad_ex (m : ℕ) :
        ∃ ω : ℂ, R₀ ≤ ‖ω‖ ∧ ‖ω‖ ≤ (S (N + m)) ^ 2 ∧
          unintegratedCounting (fun z ↦ (g z - ω)⁻¹) (S (N + m)) ≤ K := by
      have hnb := hbad (N + m) (Nat.le_add_right N m)
      dsimp only [Good] at hnb
      push Not at hnb
      exact hnb
    let ω : ℕ → ℂ := fun m ↦ Classical.choose (hbad_ex m)
    have hω_lo (m : ℕ) : R₀ ≤ ‖ω m‖ := (Classical.choose_spec (hbad_ex m)).1
    have hω_hi (m : ℕ) : ‖ω m‖ ≤ (S (N + m)) ^ 2 := (Classical.choose_spec (hbad_ex m)).2.1
    have hω_cnt (m : ℕ) : unintegratedCounting (fun z ↦ (g z - ω m)⁻¹) (S (N + m)) ≤ K :=
      (Classical.choose_spec (hbad_ex m)).2.2
    have hstep (m : ℕ) : ‖ω (m + 1) - ω m‖ ≤ 1 / (2 : ℝ) ^ (m + 2) := by
      have hSn_ge1 : 1 ≤ S (N + m) := by linarith [hS_ge10 (N + m)]
      have hpow24 : (S (N + m)) ^ 2 ≤ (S (N + m)) ^ 4 :=
        pow_le_pow_right₀ hSn_ge1 (by norm_num)
      have hωm_hi4 : ‖ω m‖ ≤ (S (N + m)) ^ 4 := (hω_hi m).trans hpow24
      have hωm1_hi4 : ‖ω (m + 1)‖ ≤ (S (N + m)) ^ 4 := by
        have h1 : ‖ω (m + 1)‖ ≤ (S ((N + m) + 1)) ^ 2 := by
          simpa [Nat.add_assoc] using hω_hi (m + 1)
        exact h1.trans (hS_sq_le_pow4 (N + m))
      have hcnt_m1 : unintegratedCounting (fun z ↦ (g z - ω (m + 1))⁻¹) (S (N + m)) ≤ K := by
        have hle : S (N + m) ≤ S (N + (m + 1)) :=
          hS_mono.monotone (Nat.add_le_add_left (Nat.le_succ m) N)
        exact (unintegratedCounting_mono _ hle).trans (hω_cnt (m + 1))
      have hc := hconc (S (N + m)) (hr_star_r0.trans (hS_ge_star (N + m)))
        (hS_T1 (N + m)) (hS_reg (N + m)) (ω (m + 1)) (ω m)
        (hω_lo (m + 1)) hωm1_hi4 (hω_lo m) hωm_hi4 hcnt_m1 (hω_cnt m)
      have hexp := hS_exp_le (N + m)
      have hpow_mono : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (N + m + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv_le : 1 / (2 : ℝ) ^ (N + m + 2) ≤ 1 / (2 : ℝ) ^ (m + 2) :=
        one_div_le_one_div_of_le (by positivity) hpow_mono
      exact hc.trans (hexp.trans hdiv_le)
    have hdist (m : ℕ) : ‖ω m - ω 0‖ ≤ 1 / 2 - 1 / (2 : ℝ) ^ (m + 1) := by
      induction m with
      | zero => simp
      | succ k ih =>
        have htri : ‖ω (k + 1) - ω 0‖ ≤ ‖ω (k + 1) - ω k‖ + ‖ω k - ω 0‖ := by
          have : ω (k + 1) - ω 0 = (ω (k + 1) - ω k) + (ω k - ω 0) := by ring
          rw [this]
          exact norm_add_le _ _
        have halg : 1 / (2 : ℝ) ^ (k + 2) + (1 / 2 - 1 / (2 : ℝ) ^ (k + 1)) =
            1 / 2 - 1 / (2 : ℝ) ^ (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
          field_simp
          ring
        linarith [hstep k]
    have hω_bdd (m : ℕ) : ‖ω m‖ ≤ ‖ω 0‖ + 1 := by
      have htri : ‖ω m‖ ≤ ‖ω m - ω 0‖ + ‖ω 0‖ := by
        calc ‖ω m‖ = ‖(ω m - ω 0) + ω 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖ω m - ω 0‖ + ‖ω 0‖ := norm_add_le _ _
      have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m + 1) := by positivity
      linarith [hdist m]
    let R₀' : ℝ := max R₀ (‖ω 0‖ + 3)
    have hR₀'_pos : 0 < R₀' := lt_of_lt_of_le hR₀_pos (le_max_left _ _)
    have htend_N : Tendsto (fun m : ℕ ↦ S (N + m)) atTop atTop :=
      hS_tendsto.comp ((tendsto_add_atTop_nat N).congr fun m ↦ Nat.add_comm m N)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend_N.eventually (eventually_ge_atTop R₀'))
    refine ⟨R₀', hR₀'_pos, fun k ↦ S (N + M + k),
      hS_mono.comp (fun a b hab ↦ by omega),
      hS_tendsto.comp ((tendsto_add_atTop_nat (N + M)).congr fun k ↦ Nat.add_comm k (N + M)),
      fun k ↦ (hM M le_rfl).trans (hS_mono.monotone (Nat.le_add_right (N + M) k)), ?_⟩
    intro k r hr ω' hω'_lo hω'_hi
    by_contra hle
    push Not at hle
    have hcnt' : unintegratedCounting (fun z ↦ (g z - ω')⁻¹) (S (N + M + k)) ≤ K :=
      (unintegratedCounting_mono _ hr.1).trans hle
    have hSn_ge1 : 1 ≤ S (N + M + k) := by linarith [hS_ge10 (N + M + k)]
    have hpow24 : (S (N + M + k)) ^ 2 ≤ (S (N + M + k)) ^ 4 :=
      pow_le_pow_right₀ hSn_ge1 (by norm_num)
    have hω'_hi4 : ‖ω'‖ ≤ (S (N + M + k)) ^ 4 := (hω'_hi.trans hr.2).trans hpow24
    have hωMk_hi4 : ‖ω (M + k)‖ ≤ (S (N + M + k)) ^ 4 := by
      have h1 : ‖ω (M + k)‖ ≤ (S (N + M + k)) ^ 2 := by
        simpa [Nat.add_assoc] using hω_hi (M + k)
      exact h1.trans hpow24
    have hcnt_Mk : unintegratedCounting (fun z ↦ (g z - ω (M + k))⁻¹) (S (N + M + k)) ≤ K := by
      simpa [Nat.add_assoc] using hω_cnt (M + k)
    have hc := hconc (S (N + M + k)) (hr_star_r0.trans (hS_ge_star (N + M + k)))
      (hS_T1 (N + M + k)) (hS_reg (N + M + k)) ω' (ω (M + k))
      ((le_max_left _ _).trans hω'_lo) hω'_hi4
      (hω_lo (M + k)) hωMk_hi4 hcnt' hcnt_Mk
    have hclose : ‖ω' - ω (M + k)‖ ≤ 1 := by
      have h1 : 1 / (2 : ℝ) ^ (N + M + k + 2) ≤ 1 := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N + M + k + 2) := one_le_pow₀ (by norm_num)
        exact div_le_one_of_le₀ hge1 (by positivity)
      exact hc.trans ((hS_exp_le (N + M + k)).trans h1)
    have htri : ‖ω'‖ ≤ ‖ω' - ω (M + k)‖ + ‖ω (M + k)‖ := by
      calc ‖ω'‖ = ‖(ω' - ω (M + k)) + ω (M + k)‖ := by rw [sub_add_cancel]
        _ ≤ ‖ω' - ω (M + k)‖ + ‖ω (M + k)‖ := norm_add_le _ _
    have hlo3 : ‖ω 0‖ + 3 ≤ ‖ω'‖ := (le_max_right _ _).trans hω'_lo
    linarith [hω_bdd (M + k)]

end

end ValueDistribution

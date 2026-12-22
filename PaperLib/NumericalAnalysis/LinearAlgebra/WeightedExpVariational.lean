module

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedExpIntegral

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Variational Structure of Weighted Exponential Small-Ball Probabilities

This module establishes the variational derivative characterization and two-value maximizer
structure theorem for the cumulative distribution function `w ↦ P(∑ i, w i * E_i ≤ α)` on the
standard probability simplex:

1. **Variational kernel and root bound**: computing the partial derivatives of the two-weight
   double integral representation `twoWeightK` along `w_i ↦ w_i + t, w_j ↦ w_j - t`, equating
   the directional derivatives to differences of the one-weight kernel `expKernelPhi`, and showing
   by Rolle's theorem and unimodality (`ProbabilityTheory.weightedExpPDF_unimodal`) that
   `expKernelPhi` attains any constant at most twice on `(0, ∞)`.
2. **Splitting inequality and two-value maximizer theorem**: proving the pointwise two-weight
   splitting strict inequality `p_2(b + ε, b - ε; t) > p_2(b, b; t)` for `t < 3(b - ε)` via
   three applications of the mean value theorem, ruling out repeated largest weights, and
   concluding `ProbabilityTheory.exists_two_val_maximizer_weighted_exp`.

## Main declarations

- `ProbabilityTheory.expKernelPhi`, `ProbabilityTheory.expKernelPhi_def`,
  `ProbabilityTheory.expKernelPhi_eq_of_isMaxOn`,
  `ProbabilityTheory.expKernelPhi_at_most_two_roots`,
  `ProbabilityTheory.exists_two_val_maximizer_weighted_exp`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped BigOperators ENNReal NNReal Topology Interval

namespace ProbabilityTheory

/-! ### 1. Variational kernel, partial derivatives, and root bound -/

/-- First-order variational kernel
`Φ_ws(α, v) = p_ws(α) - ∫ t in 0..α, exp (-t / v) * p'_ws(α - t)` associated with the
cumulative distribution function `w ↦ P(∑ i, w i * E_i ≤ α)` of weighted exponential sums. -/
noncomputable def expKernelPhi (ws : List ℝ) (α v : ℝ) : ℝ :=
  weightedExpPDF ws α -
    ∫ t in (0 : ℝ)..α, Real.exp (-t / v) * weightedExpPDFDeriv ws (α - t)

/-- Definitional unfolding of `ProbabilityTheory.expKernelPhi`. -/
theorem expKernelPhi_def (ws : List ℝ) (α v : ℝ) :
    expKernelPhi ws α v =
      weightedExpPDF ws α -
        ∫ t in (0 : ℝ)..α, Real.exp (-t / v) * weightedExpPDFDeriv ws (α - t) := by
  rfl

private lemma hasDerivAt_oneWeightCDF {v₀ : ℝ} (hv₀ : 0 < v₀) {ws_tail : List ℝ}
    (hne : ws_tail ≠ []) (hws : ∀ w ∈ ws_tail, 0 < w) {α : ℝ} (hα : 0 ≤ α) :
    HasDerivAt
      (fun v : ℝ ↦ ∫ y in (0 : ℝ)..α, (1 - Real.exp (-(α - y) / v)) * weightedExpPDF ws_tail y)
      (-expKernelPhi (v₀ :: ws_tail) α v₀) v₀ := by
  let h := weightedExpPDF ws_tail
  let ws := v₀ :: ws_tail
  let f := weightedExpPDF ws
  let f' := weightedExpPDFDeriv ws
  have hws_all : ∀ w ∈ ws, 0 < w := fun w hw ↦ by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hv₀
    · exact hws w hw
  have hcont_h : Continuous h := continuous_weightedExpPDF ws_tail
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := α)).exists_bound_of_continuousOn
    hcont_h.continuousOn
  let M' : ℝ := max M 0
  let F : ℝ → ℝ → ℝ := fun v y ↦ (1 - Real.exp (-(α - y) / v)) * h y
  let F' : ℝ → ℝ → ℝ := fun v y ↦ -(v ^ 2)⁻¹ * (α - y) * Real.exp (-(α - y) / v) * h y
  let s : Set ℝ := Ioo (v₀ / 2) (2 * v₀)
  have hs : s ∈ 𝓝 v₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hdiff_F : HasDerivAt (fun v ↦ ∫ y in (0 : ℝ)..α, F v y)
      (∫ y in (0 : ℝ)..α, F' v₀ y) v₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (μ := volume) (a := 0) (b := α)
      (bound := fun _ ↦ ((v₀ / 2) ^ 2)⁻¹ * α * M') hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun v ↦ ?_
      exact (by fun_prop : Continuous (F v)).aestronglyMeasurable.restrict
    · exact ((by fun_prop : Continuous (F v₀)).intervalIntegrable 0 α)
    · exact (by fun_prop : Continuous (F' v₀)).aestronglyMeasurable.restrict
    · refine ae_of_all _ fun y hy v hv ↦ ?_
      have hy' : y ∈ Icc (0 : ℝ) α := by
        rw [uIoc_of_le hα] at hy; exact Ioc_subset_Icc_self hy
      have hv0 : 0 < v₀ / 2 := half_pos hv₀
      have hv_pos : 0 < v := hv0.trans hv.1
      have hsq : (v₀ / 2) ^ 2 ≤ v ^ 2 := by nlinarith [hv.1]
      have hinv : (v ^ 2)⁻¹ ≤ ((v₀ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      have hexp_le : Real.exp (-(α - y) / v) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hy'.2]) hv_pos.le)
      have hay : |α - y| ≤ α := abs_le.mpr ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
      have hh_bd : ‖h y‖ ≤ M' := (hM y hy').trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < (v ^ 2)⁻¹), abs_of_pos (Real.exp_pos _),
        ← Real.norm_eq_abs]
      have h12 : (v ^ 2)⁻¹ * |α - y| * Real.exp (-(α - y) / v) ≤
          ((v₀ / 2) ^ 2)⁻¹ * α * 1 := by gcongr
      calc (v ^ 2)⁻¹ * |α - y| * Real.exp (-(α - y) / v) * ‖h y‖
          ≤ ((v₀ / 2) ^ 2)⁻¹ * α * 1 * M' :=
            mul_le_mul h12 hh_bd (norm_nonneg _) (by positivity)
        _ = ((v₀ / 2) ^ 2)⁻¹ * α * M' := by ring
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun y _ v hv ↦ ?_
      have hv_ne : v ≠ 0 := (half_pos hv₀ |>.trans hv.1).ne'
      have h1 : HasDerivAt (fun x : ℝ ↦ -(α - y) / x) ((α - y) / v ^ 2) v := by
        have ha := (hasDerivAt_inv hv_ne).const_mul (-(α - y))
        have hfn : (fun x : ℝ ↦ -(α - y) / x) = fun x ↦ -(α - y) * x⁻¹ := by
          ext x; rw [div_eq_mul_inv]
        rw [hfn]
        refine ha.congr_deriv ?_
        field_simp [hv_ne]
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(α - y) / x))
          (-(v ^ 2)⁻¹ * (α - y) * Real.exp (-(α - y) / v)) v := by
        refine ((hasDerivAt_const v (1 : ℝ)).fun_sub h1.exp).congr_deriv ?_
        ring
      exact h2.mul_const (h y)
  have hf_cont : Continuous f := continuous_weightedExpPDF ws
  have hf'_cont : Continuous f' := continuous_weightedExpPDFDeriv ws
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (f' y) y :=
    hasDerivAt_weightedExpPDF fun w hw ↦ (hws_all w hw).ne'
  have hode : ∀ y : ℝ, f y + v₀ * f' y = h y := fun y ↦
    weightedExpPDF_add_mul_deriv hv₀.ne' hne (fun w hw ↦ (hws w hw).ne') y
  let K : ℝ → ℝ := fun y ↦ v₀ * (α - y) * Real.exp (-(α - y) / v₀) * f y
  let K' : ℝ → ℝ := fun y ↦
    (α - y) * Real.exp (-(α - y) / v₀) * h y - v₀ * Real.exp (-(α - y) / v₀) * f y
  have hexp_y : ∀ y : ℝ, HasDerivAt (fun t ↦ Real.exp (-(α - t) / v₀))
      (v₀⁻¹ * Real.exp (-(α - y) / v₀)) y := fun y ↦ by
    have hfn : (fun t : ℝ ↦ Real.exp (-(α - t) / v₀)) = fun t ↦ Real.exp ((t - α) / v₀) := by
      ext t; congr 1; ring
    rw [hfn]
    have ha := (((hasDerivAt_id' y).sub_const α).div_const v₀).exp
    refine ha.congr_deriv ?_
    have hsub : (y - α) / v₀ = -(α - y) / v₀ := by ring
    rw [hsub]
    field_simp [hv₀.ne']
  have hK_deriv : ∀ y ∈ [[(0 : ℝ), α]], HasDerivAt K (K' y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t ↦ v₀ * (α - t)) (-v₀) y := by
      have ha := ((hasDerivAt_const y α).fun_sub (hasDerivAt_id' y)).const_mul v₀
      exact ha.congr_deriv (by ring)
    have h12 := (h1.fun_mul (hexp_y y)).fun_mul (hf_deriv y)
    refine h12.congr_deriv ?_
    dsimp [K']
    rw [← hode y]
    field_simp [hv₀.ne']
    ring
  have hK_int : IntervalIntegrable K' volume 0 α :=
    ((by fun_prop : Continuous fun y ↦ (α - y) * Real.exp (-(α - y) / v₀) * h y).fun_sub
      ((by fun_prop : Continuous fun y ↦
        v₀ * Real.exp (-(α - y) / v₀)).fun_mul hf_cont)).intervalIntegrable 0 α
  have hK_ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hK_deriv hK_int
  have hf0 : f 0 = 0 := by
    refine weightedExpPDF_zero_of_two_le ?_
    dsimp [ws]
    exact Nat.succ_le_succ (List.length_pos_iff.mpr hne)
  have hK_eq0 : K α - K 0 = 0 := by simp [K, hf0]
  rw [hK_eq0] at hK_ibp
  have hsub_K : ∫ y in (0 : ℝ)..α, K' y =
      (∫ y in (0 : ℝ)..α, (α - y) * Real.exp (-(α - y) / v₀) * h y) -
        ∫ y in (0 : ℝ)..α, v₀ * Real.exp (-(α - y) / v₀) * f y :=
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y ↦
        (α - y) * Real.exp (-(α - y) / v₀) * h y).intervalIntegrable 0 α)
      (((by fun_prop : Continuous fun y ↦
        v₀ * Real.exp (-(α - y) / v₀)).fun_mul hf_cont).intervalIntegrable 0 α)
  have hI1 : ∫ y in (0 : ℝ)..α, (α - y) * Real.exp (-(α - y) / v₀) * h y =
      v₀ * ∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f y := by
    have hpull : ∫ y in (0 : ℝ)..α, v₀ * Real.exp (-(α - y) / v₀) * f y =
        v₀ * ∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    linarith [hK_ibp, hsub_K, hpull]
  let L : ℝ → ℝ := fun y ↦ Real.exp (-(α - y) / v₀) * f y
  let L' : ℝ → ℝ := fun y ↦ v₀⁻¹ * Real.exp (-(α - y) / v₀) * f y +
    Real.exp (-(α - y) / v₀) * f' y
  have hL_deriv : ∀ y ∈ [[(0 : ℝ), α]], HasDerivAt L (L' y) y := fun y _ ↦
    (hexp_y y).fun_mul (hf_deriv y)
  have hL_int : IntervalIntegrable L' volume 0 α :=
    (((by fun_prop : Continuous fun y ↦
        v₀⁻¹ * Real.exp (-(α - y) / v₀)).fun_mul hf_cont).fun_add
      ((by fun_prop : Continuous fun y ↦
        Real.exp (-(α - y) / v₀)).fun_mul hf'_cont)).intervalIntegrable 0 α
  have hL_ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv hL_int
  have hL_diff : L α - L 0 = f α := by simp [L, hf0]
  rw [hL_diff] at hL_ibp
  have hadd_L : ∫ y in (0 : ℝ)..α, L' y =
      v₀⁻¹ * (∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f y) +
        ∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f' y := by
    have h1 := intervalIntegral.integral_add (μ := volume)
      (((by fun_prop : Continuous fun y ↦
        v₀⁻¹ * Real.exp (-(α - y) / v₀)).fun_mul hf_cont).intervalIntegrable 0 α)
      (((by fun_prop : Continuous fun y ↦
        Real.exp (-(α - y) / v₀)).fun_mul hf'_cont).intervalIntegrable 0 α)
    have h2 : ∫ y in (0 : ℝ)..α, v₀⁻¹ * Real.exp (-(α - y) / v₀) * f y =
        v₀⁻¹ * ∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    dsimp [L']
    linarith
  have hI2 : v₀⁻¹ * ∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f y =
      f α - ∫ t in (0 : ℝ)..α, Real.exp (-t / v₀) * f' (α - t) := by
    have hsub_int : ∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f' y =
        ∫ t in (0 : ℝ)..α, Real.exp (-t / v₀) * f' (α - t) := by
      simpa using (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := α)
        (fun y : ℝ ↦ Real.exp (-(α - y) / v₀) * f' y) α).symm
    linarith
  refine hdiff_F.congr_deriv ?_
  have hF'_pull : ∫ y in (0 : ℝ)..α, F' v₀ y =
      -(v₀ ^ 2)⁻¹ * ∫ y in (0 : ℝ)..α, (α - y) * Real.exp (-(α - y) / v₀) * h y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [F']; ring
  rw [hF'_pull, hI1]
  have hcancel : -(v₀ ^ 2)⁻¹ * (v₀ * ∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f y) =
      -(v₀⁻¹ * ∫ y in (0 : ℝ)..α, Real.exp (-(α - y) / v₀) * f y) := by
    field_simp [hv₀.ne']
  rw [hcancel, hI2]
  rfl

private noncomputable def twoWeightJ (g : ℝ → ℝ) (α v z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(α - z), (1 - Real.exp (-(α - z - s) / v)) * g s

private noncomputable def twoWeightJv (g : ℝ → ℝ) (α v z : ℝ) : ℝ :=
  -(v ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(α - z), (α - z - s) * Real.exp (-(α - z - s) / v) * g s

private noncomputable def twoWeightK (g : ℝ → ℝ) (α u v : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..α, (u⁻¹ * Real.exp (-z / u)) * twoWeightJ g α v z

private lemma hasDerivAt_twoWeightK_param {g : ℝ → ℝ} (hg : Continuous g) {α : ℝ} (hα : 0 ≤ α)
    {u₀ v₀ : ℝ} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ twoWeightK g α (u₀ + a * t) (v₀ + b * t))
      (a * (∫ z in (0 : ℝ)..α,
          ((u₀ ^ 2)⁻¹ * (z / u₀ - 1) * Real.exp (-z / u₀)) * twoWeightJ g α v₀ z) +
        b * (∫ z in (0 : ℝ)..α, (u₀⁻¹ * Real.exp (-z / u₀)) * twoWeightJv g α v₀ z)) 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := α)).exists_bound_of_continuousOn
    hg.continuousOn
  let M' : ℝ := max M 0
  have hJ_bound : ∀ {v z : ℝ}, 0 < v → z ∈ Icc 0 α → |twoWeightJ g α v z| ≤ α * M' := by
    intro v z hv hz
    have hcz : 0 ≤ α - z := sub_nonneg.mpr hz.2
    have hle : ‖∫ s in (0 : ℝ)..(α - z), (1 - Real.exp (-(α - z - s) / v)) * g s‖ ≤
        M' * |α - z - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le hcz] at hs
        have hs_mem : s ∈ Icc (0 : ℝ) α := ⟨hs.1.le, hs.2.trans (by linarith [hz.1])⟩
        have h1 : 0 ≤ 1 - Real.exp (-(α - z - s) / v) := by
          have : -(α - z - s) / v ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hv.le
          linarith [Real.exp_le_one_iff.mpr this]
        have h2 : 1 - Real.exp (-(α - z - s) / v) ≤ 1 := by
          linarith [Real.exp_pos (-(α - z - s) / v)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, ← Real.norm_eq_abs]
        calc (1 - Real.exp (-(α - z - s) / v)) * ‖g s‖ ≤ 1 * M' :=
              mul_le_mul h2 ((hM s hs_mem).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
          _ = M' := one_mul _
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hcz] at hle
    exact hle.trans (calc M' * (α - z) ≤ M' * α :=
        mul_le_mul_of_nonneg_left (by linarith [hz.1]) (le_max_right _ _)
      _ = α * M' := mul_comm _ _)
  have hJv_bound : ∀ {v z : ℝ}, v₀ / 2 < v → z ∈ Icc 0 α →
      |twoWeightJv g α v z| ≤ ((v₀ / 2) ^ 2)⁻¹ * α ^ 2 * M' := by
    intro v z hv hz
    have hcz : 0 ≤ α - z := sub_nonneg.mpr hz.2
    have hv_pos : 0 < v := (half_pos hv₀).trans hv
    have hle : ‖∫ s in (0 : ℝ)..(α - z), (α - z - s) * Real.exp (-(α - z - s) / v) * g s‖ ≤
        (α * M') * |α - z - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le hcz] at hs
        have hs_mem : s ∈ Icc (0 : ℝ) α := ⟨hs.1.le, hs.2.trans (by linarith [hz.1])⟩
        have hexp : Real.exp (-(α - z - s) / v) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hv_pos.le)
        have has : |α - z - s| ≤ α := abs_le.mpr ⟨by linarith [hs.2], by linarith [hz.1, hs.1]⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
        have h12 : |α - z - s| * Real.exp (-(α - z - s) / v) ≤ α * 1 :=
          mul_le_mul has hexp (Real.exp_pos _).le hα
        calc |α - z - s| * Real.exp (-(α - z - s) / v) * ‖g s‖
            ≤ (α * 1) * M' :=
              mul_le_mul h12 ((hM s hs_mem).trans (le_max_left _ _)) (norm_nonneg _)
                (mul_nonneg hα zero_le_one)
          _ = α * M' := by ring
    have hinv : (v ^ 2)⁻¹ ≤ ((v₀ / 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [hv])
    dsimp [twoWeightJv]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (v ^ 2)⁻¹), ← Real.norm_eq_abs]
    rw [sub_zero, abs_of_nonneg hcz] at hle
    have h_rhs : ‖∫ s in (0 : ℝ)..α - z, (α - z - s) * Real.exp (-(α - z - s) / v) * g s‖ ≤
        α * M' * α := hle.trans
      (mul_le_mul_of_nonneg_left (by linarith [hz.1]) (mul_nonneg hα (le_max_right _ _)))
    calc (v ^ 2)⁻¹ *
          ‖∫ s in (0 : ℝ)..α - z, (α - z - s) * Real.exp (-(α - z - s) / v) * g s‖
        ≤ ((v₀ / 2) ^ 2)⁻¹ * (α * M' * α) :=
          mul_le_mul hinv h_rhs (norm_nonneg _) (by positivity)
      _ = ((v₀ / 2) ^ 2)⁻¹ * α ^ 2 * M' := by ring
  have hJ_deriv : ∀ z ∈ Icc 0 α, ∀ v ∈ Ioo (v₀ / 2) (2 * v₀),
      HasDerivAt (fun x ↦ twoWeightJ g α x z) (twoWeightJv g α v z) v := by
    intro z hz v hv
    have hcz : 0 ≤ α - z := sub_nonneg.mpr hz.2
    let s₀ : Set ℝ := Ioo (v₀ / 2) (2 * v₀)
    have hs₀ : s₀ ∈ 𝓝 v := isOpen_Ioo.mem_nhds hv
    let G : ℝ → ℝ → ℝ := fun x s ↦ (1 - Real.exp (-(α - z - s) / x)) * g s
    let G' : ℝ → ℝ → ℝ := fun x s ↦ -(x ^ 2)⁻¹ * (α - z - s) * Real.exp (-(α - z - s) / x) * g s
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (μ := volume)
      (a := (0 : ℝ)) (b := α - z) (bound := fun _ ↦ ((v₀ / 2) ^ 2)⁻¹ * α * M') hs₀
      (Filter.Eventually.of_forall fun x ↦
        (by fun_prop : Continuous (G x)).aestronglyMeasurable.restrict)
      ((by fun_prop : Continuous (G v)).intervalIntegrable 0 (α - z))
      (by fun_prop : Continuous (G' v)).aestronglyMeasurable.restrict
      (ae_of_all _ fun s hs x hx ↦ by
        rw [uIoc_of_le hcz] at hs
        have hs_mem : s ∈ Icc (0 : ℝ) α := ⟨hs.1.le, hs.2.trans (by linarith [hz.1])⟩
        have hx_pos : 0 < x := (half_pos hv₀).trans hx.1
        have hinv : (x ^ 2)⁻¹ ≤ ((v₀ / 2) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [hx.1])
        have hexp : Real.exp (-(α - z - s) / x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hx_pos.le)
        have has : |α - z - s| ≤ α := abs_le.mpr ⟨by linarith [hs.2], by linarith [hz.1, hs.1]⟩
        rw [Real.norm_eq_abs]
        dsimp [G']
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (x ^ 2)⁻¹),
          abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
        have h12 : (x ^ 2)⁻¹ * |α - z - s| * Real.exp (-(α - z - s) / x) ≤
            ((v₀ / 2) ^ 2)⁻¹ * α * 1 := by gcongr
        calc (x ^ 2)⁻¹ * |α - z - s| * Real.exp (-(α - z - s) / x) * ‖g s‖
            ≤ ((v₀ / 2) ^ 2)⁻¹ * α * 1 * M' := mul_le_mul h12
              ((hM s hs_mem).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
          _ = ((v₀ / 2) ^ 2)⁻¹ * α * M' := by ring)
      intervalIntegrable_const
      (ae_of_all _ fun s _ x hx ↦ by
        have hx_ne : x ≠ 0 := ((half_pos hv₀).trans hx.1).ne'
        have h1 : HasDerivAt (fun y : ℝ ↦ -(α - z - s) / y) ((α - z - s) / x ^ 2) x := by
          have ha := (hasDerivAt_inv hx_ne).const_mul (-(α - z - s))
          have hfn : (fun y : ℝ ↦ -(α - z - s) / y) = fun y ↦ -(α - z - s) * y⁻¹ := by
            ext y; rw [div_eq_mul_inv]
          rw [hfn]
          exact ha.congr_deriv (by field_simp [hx_ne])
        have h2 : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-(α - z - s) / y))
            (-(x ^ 2)⁻¹ * (α - z - s) * Real.exp (-(α - z - s) / x)) x :=
          ((hasDerivAt_const x (1 : ℝ)).fun_sub h1.exp).congr_deriv (by ring)
        exact h2.mul_const (g s))).2
    refine hd.congr_deriv ?_
    dsimp [twoWeightJv, G']
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  let r : ℝ := min (u₀ / (2 * (|a| + 1))) (v₀ / (2 * (|b| + 1)))
  have hr : 0 < r := lt_min (div_pos hu₀ (by positivity)) (div_pos hv₀ (by positivity))
  have hr_u : ∀ t ∈ Ioo (-r) r, u₀ + a * t ∈ Ioo (u₀ / 2) (2 * u₀) := fun t ht ↦ by
    have h1 : |t| < u₀ / (2 * (|a| + 1)) := (abs_lt.mpr ht).trans_le (min_le_left _ _)
    have h2 : |a * t| < u₀ / 2 := by
      rw [abs_mul]
      calc |a| * |t| ≤ |a| * (u₀ / (2 * (|a| + 1))) :=
            mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
        _ < (|a| + 1) * (u₀ / (2 * (|a| + 1))) := by
            nlinarith [div_pos hu₀ (by positivity : 0 < 2 * (|a| + 1))]
        _ = u₀ / 2 := by field_simp
    have h3 := abs_lt.mp h2
    exact ⟨by linarith, by linarith⟩
  have hr_v : ∀ t ∈ Ioo (-r) r, v₀ + b * t ∈ Ioo (v₀ / 2) (2 * v₀) := fun t ht ↦ by
    have h1 : |t| < v₀ / (2 * (|b| + 1)) := (abs_lt.mpr ht).trans_le (min_le_right _ _)
    have h2 : |b * t| < v₀ / 2 := by
      rw [abs_mul]
      calc |b| * |t| ≤ |b| * (v₀ / (2 * (|b| + 1))) :=
            mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
        _ < (|b| + 1) * (v₀ / (2 * (|b| + 1))) := by
            nlinarith [div_pos hv₀ (by positivity : 0 < 2 * (|b| + 1))]
        _ = v₀ / 2 := by field_simp
    have h3 := abs_lt.mp h2
    exact ⟨by linarith, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun t z ↦
    ((u₀ + a * t)⁻¹ * Real.exp (-z / (u₀ + a * t))) * twoWeightJ g α (v₀ + b * t) z
  let Φ' : ℝ → ℝ → ℝ := fun t z ↦
    a * (((u₀ + a * t) ^ 2)⁻¹ * (z / (u₀ + a * t) - 1) * Real.exp (-z / (u₀ + a * t))) *
        twoWeightJ g α (v₀ + b * t) z +
      b * ((u₀ + a * t)⁻¹ * Real.exp (-z / (u₀ + a * t))) * twoWeightJv g α (v₀ + b * t) z
  have hJ_cont : ∀ v : ℝ, v ≠ 0 → Continuous (twoWeightJ g α v) := fun v hv ↦ by
    change Continuous fun z ↦ ∫ s in (0 : ℝ)..(α - z), (1 - Real.exp (-(α - z - s) / v)) * g s
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z s ↦ (1 - Real.exp (-(α - z - s) / v)) * g s) (by fun_prop)
      (continuous_const.sub continuous_id)
  have hJv_cont : ∀ v : ℝ, v ≠ 0 → Continuous (twoWeightJv g α v) := fun v hv ↦ by
    change Continuous fun z ↦
      -(v ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(α - z), (α - z - s) * Real.exp (-(α - z - s) / v) * g s
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun z s ↦ (α - z - s) * Real.exp (-(α - z - s) / v) * g s) (by fun_prop)
        (continuous_const.sub continuous_id))
  let B : ℝ := |a| * (((u₀ / 2) ^ 2)⁻¹ * (α / (u₀ / 2) + 1)) * (α * M') +
    |b| * (u₀ / 2)⁻¹ * (((v₀ / 2) ^ 2)⁻¹ * α ^ 2 * M')
  let sK : Set ℝ := Ioo (-r) r
  have hsK : sK ∈ 𝓝 0 := isOpen_Ioo.mem_nhds ⟨by linarith, hr⟩
  have hd_K := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Φ) (F' := Φ') (μ := volume) (a := (0 : ℝ)) (b := α) (bound := fun _ ↦ B) hsK
    (Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : u₀ + a * t = 0
      · have hΦ0 : Φ t = 0 := by ext z; simp [Φ, ht]
        rw [hΦ0]; exact continuous_const.aestronglyMeasurable.restrict
      · by_cases hvt : v₀ + b * t = 0
        · have hJ0 : Continuous (twoWeightJ g α 0) := by
            change Continuous fun z ↦
              ∫ s in (0 : ℝ)..(α - z), (1 - Real.exp (-(α - z - s) / 0)) * g s
            simp only [div_zero, Real.exp_zero, sub_self, zero_mul,
              intervalIntegral.integral_zero]
            exact continuous_const
          have h1 : Continuous fun z : ℝ ↦
              (u₀ + a * t)⁻¹ * Real.exp (-z / (u₀ + a * t)) := by fun_prop
          have : Continuous (Φ t) := h1.fun_mul (hvt ▸ hJ0)
          exact this.aestronglyMeasurable.restrict
        · have h1 : Continuous fun z : ℝ ↦
              (u₀ + a * t)⁻¹ * Real.exp (-z / (u₀ + a * t)) := by fun_prop
          have : Continuous (Φ t) := h1.fun_mul (hJ_cont _ hvt)
          exact this.aestronglyMeasurable.restrict)
    (by
      have h1 : Continuous fun z : ℝ ↦ u₀⁻¹ * Real.exp (-z / u₀) := by fun_prop
      have hΦ0 : Continuous (Φ 0) := by
        change Continuous fun z ↦ (u₀ + a * 0)⁻¹ * Real.exp (-z / (u₀ + a * 0)) *
          twoWeightJ g α (v₀ + b * 0) z
        simpa only [mul_zero, add_zero] using h1.fun_mul (hJ_cont v₀ hv₀.ne')
      exact hΦ0.intervalIntegrable 0 α)
    (by
      have h1 : Continuous fun z : ℝ ↦
          a * ((u₀ ^ 2)⁻¹ * (z / u₀ - 1) * Real.exp (-z / u₀)) := by fun_prop
      have h2 : Continuous fun z : ℝ ↦ b * (u₀⁻¹ * Real.exp (-z / u₀)) := by fun_prop
      have hΦ'0 : Continuous (Φ' 0) := by
        change Continuous fun z ↦
          a * (((u₀ + a * 0) ^ 2)⁻¹ * (z / (u₀ + a * 0) - 1) *
            Real.exp (-z / (u₀ + a * 0))) * twoWeightJ g α (v₀ + b * 0) z +
          b * ((u₀ + a * 0)⁻¹ * Real.exp (-z / (u₀ + a * 0))) *
            twoWeightJv g α (v₀ + b * 0) z
        simpa only [mul_zero, add_zero] using
          (h1.fun_mul (hJ_cont v₀ hv₀.ne')).fun_add (h2.fun_mul (hJv_cont v₀ hv₀.ne'))
      exact hΦ'0.aestronglyMeasurable.restrict)
    (ae_of_all _ fun z hz t ht ↦ by
      rw [uIoc_of_le hα] at hz
      have hz_mem : z ∈ Icc (0 : ℝ) α := Ioc_subset_Icc_self hz
      have hut := hr_u t ht
      have hvt := hr_v t ht
      have hu_pos : 0 < u₀ + a * t := (half_pos hu₀).trans hut.1
      have hv_pos : 0 < v₀ + b * t := (half_pos hv₀).trans hvt.1
      have hinv1 : ((u₀ + a * t) ^ 2)⁻¹ ≤ ((u₀ / 2) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith [hut.1])
      have hinv2 : (u₀ + a * t)⁻¹ ≤ (u₀ / 2)⁻¹ := inv_anti₀ (half_pos hu₀) hut.1.le
      have hexp : Real.exp (-z / (u₀ + a * t)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hz_mem.1]) hu_pos.le)
      have hz_bd : |z / (u₀ + a * t) - 1| ≤ α / (u₀ / 2) + 1 := by
        have h1 : 0 ≤ z / (u₀ + a * t) := div_nonneg hz_mem.1 hu_pos.le
        have h2 : z / (u₀ + a * t) ≤ α / (u₀ / 2) :=
          div_le_div₀ hα hz_mem.2 (half_pos hu₀) hut.1.le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs]
      dsimp [Φ']
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < ((u₀ + a * t) ^ 2)⁻¹),
          abs_of_pos (Real.exp_pos _)]
        have h_part1 : ((u₀ + a * t) ^ 2)⁻¹ * |z / (u₀ + a * t) - 1| *
            Real.exp (-z / (u₀ + a * t)) ≤ ((u₀ / 2) ^ 2)⁻¹ * (α / (u₀ / 2) + 1) * 1 := by
          gcongr
        have h_part2 : |twoWeightJ g α (v₀ + b * t) z| ≤ α * M' := hJ_bound hv_pos hz_mem
        calc |a| * (((u₀ + a * t) ^ 2)⁻¹ * |z / (u₀ + a * t) - 1| *
              Real.exp (-z / (u₀ + a * t))) * |twoWeightJ g α (v₀ + b * t) z|
            ≤ |a| * (((u₀ / 2) ^ 2)⁻¹ * (α / (u₀ / 2) + 1) * 1) * (α * M') :=
              mul_le_mul (mul_le_mul_of_nonneg_left h_part1 (abs_nonneg _)) h_part2
                (abs_nonneg _) (by positivity)
          _ = |a| * (((u₀ / 2) ^ 2)⁻¹ * (α / (u₀ / 2) + 1)) * (α * M') := by ring
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
          abs_of_pos (Real.exp_pos _)]
        have h_part1 : (u₀ + a * t)⁻¹ * Real.exp (-z / (u₀ + a * t)) ≤ (u₀ / 2)⁻¹ * 1 :=
          mul_le_mul hinv2 hexp (Real.exp_pos _).le (by positivity)
        have h_part2 : |twoWeightJv g α (v₀ + b * t) z| ≤ ((v₀ / 2) ^ 2)⁻¹ * α ^ 2 * M' :=
          hJv_bound hvt.1 hz_mem
        calc |b| * ((u₀ + a * t)⁻¹ * Real.exp (-z / (u₀ + a * t))) *
              |twoWeightJv g α (v₀ + b * t) z|
            ≤ |b| * ((u₀ / 2)⁻¹ * 1) * (((v₀ / 2) ^ 2)⁻¹ * α ^ 2 * M') :=
              mul_le_mul (mul_le_mul_of_nonneg_left h_part1 (abs_nonneg _)) h_part2
                (abs_nonneg _) (by positivity)
          _ = |b| * (u₀ / 2)⁻¹ * (((v₀ / 2) ^ 2)⁻¹ * α ^ 2 * M') := by ring)
    intervalIntegrable_const
    (ae_of_all _ fun z hz t ht ↦ by
      rw [uIoc_of_le hα] at hz
      have hz_mem : z ∈ Icc (0 : ℝ) α := Ioc_subset_Icc_self hz
      have hut := hr_u t ht
      have hvt := hr_v t ht
      have hu_ne : u₀ + a * t ≠ 0 := ((half_pos hu₀).trans hut.1).ne'
      have hu_deriv : HasDerivAt (fun s : ℝ ↦ u₀ + a * s) a t := by
        simpa using (hasDerivAt_const t u₀).fun_add ((hasDerivAt_id' t).const_mul a)
      have hv_deriv : HasDerivAt (fun s : ℝ ↦ v₀ + b * s) b t := by
        simpa using (hasDerivAt_const t v₀).fun_add ((hasDerivAt_id' t).const_mul b)
      have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-((u₀ + a * t) ^ 2)⁻¹) (u₀ + a * t) := by
        simpa using hasDerivAt_inv hu_ne
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-z / x))
          ((z / (u₀ + a * t) ^ 2) * Real.exp (-z / (u₀ + a * t))) (u₀ + a * t) := by
        have harg : HasDerivAt (fun x : ℝ ↦ -z / x) (z / (u₀ + a * t) ^ 2) (u₀ + a * t) := by
          have ha := (hasDerivAt_inv hu_ne).const_mul (-z)
          have hfn : (fun x : ℝ ↦ -z / x) = fun x ↦ (-z) * x⁻¹ := by
            ext x; rw [div_eq_mul_inv]
          rw [hfn]
          refine ha.congr_deriv ?_
          field_simp [hu_ne]
        exact harg.exp.congr_deriv (by ring)
      have hA_x : HasDerivAt (fun x : ℝ ↦ x⁻¹ * Real.exp (-z / x))
          (((u₀ + a * t) ^ 2)⁻¹ * (z / (u₀ + a * t) - 1) * Real.exp (-z / (u₀ + a * t)))
          (u₀ + a * t) := by
        refine (hinv.fun_mul hexp).congr_deriv ?_
        field_simp [hu_ne]
        ring
      have hA := hA_x.comp t hu_deriv
      have hB := (hJ_deriv z hz_mem (v₀ + b * t) hvt).comp t hv_deriv
      exact (hA.fun_mul hB).congr_deriv (by dsimp [Φ']; ring))).2
  refine hd_K.congr_deriv ?_
  have h1 : Continuous fun z ↦
      a * ((u₀ ^ 2)⁻¹ * (z / u₀ - 1) * Real.exp (-z / u₀)) * twoWeightJ g α v₀ z := by
    have h1a : Continuous fun z : ℝ ↦
        a * ((u₀ ^ 2)⁻¹ * (z / u₀ - 1) * Real.exp (-z / u₀)) := by fun_prop
    exact h1a.fun_mul (hJ_cont v₀ hv₀.ne')
  have h2 : Continuous fun z ↦ b * (u₀⁻¹ * Real.exp (-z / u₀)) * twoWeightJv g α v₀ z := by
    have h2a : Continuous fun z : ℝ ↦ b * (u₀⁻¹ * Real.exp (-z / u₀)) := by fun_prop
    exact h2a.fun_mul (hJv_cont v₀ hv₀.ne')
  have hadd := intervalIntegral.integral_add (μ := volume)
    (h1.intervalIntegrable 0 α) (h2.intervalIntegrable 0 α)
  have ha_pull : ∫ z in (0 : ℝ)..α,
      a * ((u₀ ^ 2)⁻¹ * (z / u₀ - 1) * Real.exp (-z / u₀)) * twoWeightJ g α v₀ z =
      a * ∫ z in (0 : ℝ)..α, ((u₀ ^ 2)⁻¹ * (z / u₀ - 1) * Real.exp (-z / u₀)) *
        twoWeightJ g α v₀ z := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  have hb_pull : ∫ z in (0 : ℝ)..α, b * (u₀⁻¹ * Real.exp (-z / u₀)) * twoWeightJv g α v₀ z =
      b * ∫ z in (0 : ℝ)..α, (u₀⁻¹ * Real.exp (-z / u₀)) * twoWeightJv g α v₀ z := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  have hΦ'_eq : ∫ z in (0 : ℝ)..α, Φ' 0 z =
      (∫ z in (0 : ℝ)..α,
        a * ((u₀ ^ 2)⁻¹ * (z / u₀ - 1) * Real.exp (-z / u₀)) * twoWeightJ g α v₀ z) +
      ∫ z in (0 : ℝ)..α, b * (u₀⁻¹ * Real.exp (-z / u₀)) * twoWeightJv g α v₀ z := by
    simpa [Φ'] using hadd
  linarith

/-- For positive weights `ws` of length at least `2` and `α > 0`, the variational kernel
`v ↦ expKernelPhi ws α v` attains any constant value `C` at most twice on `(0, ∞)`. -/
theorem expKernelPhi_at_most_two_roots {ws : List ℝ} (hlen : 2 ≤ ws.length)
    (hws : ∀ w ∈ ws, 0 < w) {α : ℝ} (hα : 0 < α) {v₁ v₂ v₃ C : ℝ}
    (hv₁ : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃)
    (hC1 : expKernelPhi ws α v₁ = C) (hC2 : expKernelPhi ws α v₂ = C)
    (hC3 : expKernelPhi ws α v₃ = C) : False := by
  have hne : ws ≠ [] := List.ne_nil_of_length_pos (by omega)
  let f := weightedExpPDF ws
  let f' := weightedExpPDFDeriv ws
  have hf_cont : Continuous f := continuous_weightedExpPDF ws
  have hf'_cont : Continuous f' := continuous_weightedExpPDFDeriv ws
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (f' y) y :=
    hasDerivAt_weightedExpPDF fun w hw ↦ (hws w hw).ne'
  have hf0 : f 0 = 0 := weightedExpPDF_zero_of_two_le hlen
  have hfα_pos : 0 < f α := weightedExpPDF_pos hne hws hα
  let ψ : ℝ → ℝ := fun μ ↦ f α - ∫ t in (0 : ℝ)..α, Real.exp (-μ * t) * f' (α - t)
  let ψ' : ℝ → ℝ := fun μ ↦ ∫ t in (0 : ℝ)..α, t * Real.exp (-μ * t) * f' (α - t)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := α)).exists_bound_of_continuousOn
    hf'_cont.continuousOn
  let M' : ℝ := max M 0
  have hψ_deriv : ∀ μ : ℝ, HasDerivAt ψ (ψ' μ) μ := fun μ ↦ by
    let F : ℝ → ℝ → ℝ := fun m t ↦ Real.exp (-m * t) * f' (α - t)
    let F' : ℝ → ℝ → ℝ := fun m t ↦ -t * Real.exp (-m * t) * f' (α - t)
    let s : Set ℝ := Ioo (μ - 1) (μ + 1)
    have hs : s ∈ 𝓝 μ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (μ := volume)
      (a := (0 : ℝ)) (b := α) (bound := fun _ ↦ α * Real.exp ((|μ| + 1) * α) * M') hs
      (Filter.Eventually.of_forall fun m ↦
        (by fun_prop : Continuous (F m)).aestronglyMeasurable.restrict)
      ((by fun_prop : Continuous (F μ)).intervalIntegrable 0 α)
      (by fun_prop : Continuous (F' μ)).aestronglyMeasurable.restrict
      (ae_of_all _ fun t ht m hm ↦ by
        rw [uIoc_of_le hα.le] at ht
        have ht_mem : t ∈ Icc (0 : ℝ) α := Ioc_subset_Icc_self ht
        have hat_mem : α - t ∈ Icc (0 : ℝ) α := ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
        have hm_bd : -m * t ≤ (|μ| + 1) * α := by
          have : |m| ≤ |μ| + 1 := abs_le.mpr ⟨by linarith [hm.1, neg_abs_le μ],
            by linarith [hm.2, le_abs_self μ]⟩
          calc -m * t ≤ |m| * t := mul_le_mul_of_nonneg_right (neg_le_abs m) ht_mem.1
            _ ≤ (|μ| + 1) * α := mul_le_mul this ht_mem.2 ht_mem.1 (by positivity)
        rw [Real.norm_eq_abs]
        dsimp [F']
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht_mem.1, abs_of_pos (Real.exp_pos _),
          ← Real.norm_eq_abs]
        have h1 : t * Real.exp (-m * t) ≤ α * Real.exp ((|μ| + 1) * α) :=
          mul_le_mul ht_mem.2 (Real.exp_le_exp.mpr hm_bd) (Real.exp_pos _).le hα.le
        exact mul_le_mul h1 ((hM (α - t) hat_mem).trans (le_max_left _ _))
          (norm_nonneg _) (by positivity))
      intervalIntegrable_const
      (ae_of_all _ fun t _ m _ ↦ by
        have ha := ((hasDerivAt_id' m).neg.mul_const t).exp
        exact (ha.mul_const (f' (α - t))).congr_deriv (by dsimp [F']; ring))).2
    refine ((hasDerivAt_const μ (f α)).fun_sub hd).congr_deriv ?_
    dsimp [ψ', F']
    rw [zero_sub, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  obtain ⟨y₀, hy₀_nn, hpos, hneg⟩ := weightedExpPDF_unimodal hne hws
  have hy₀_pos : 0 < y₀ := by
    rcases hy₀_nn.eq_or_lt with rfl | hy₀_gt
    · have hint_nonpos : ∫ y in (0 : ℝ)..α, f' y ≤ 0 := by
        rw [intervalIntegral.integral_of_le hα.le]
        exact setIntegral_nonpos measurableSet_Ioc fun y hy ↦ hneg y hy.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hf_deriv y) (hf'_cont.intervalIntegrable 0 α)
      linarith [hf0, hfα_pos]
    · exact hy₀_gt
  have hψ_at_most_two : ∀ {μ₁ μ₂ μ₃ : ℝ}, 0 < μ₁ → μ₁ < μ₂ → μ₂ < μ₃ →
      ψ μ₁ = C → ψ μ₂ = C → ψ μ₃ = C → False := by
    intro μ₁ μ₂ μ₃ hμ₁ h12' h23' hq1 hq2 hq3
    have hψ_cont : Continuous ψ :=
      continuous_iff_continuousAt.mpr fun μ ↦ (hψ_deriv μ).continuousAt
    obtain ⟨ν₁, hν₁, hq'1⟩ := exists_hasDerivAt_eq_zero h12' hψ_cont.continuousOn
      (hq1.trans hq2.symm) fun μ _ ↦ hψ_deriv μ
    obtain ⟨ν₂, hν₂, hq'2⟩ := exists_hasDerivAt_eq_zero h23' hψ_cont.continuousOn
      (hq2.trans hq3.symm) fun μ _ ↦ hψ_deriv μ
    have hν₁₂ : ν₁ < ν₂ := hν₁.2.trans hν₂.1
    have h_ae_ne : ∀ a : ℝ, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) α), t ≠ a := fun a ↦ by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      change (volume.restrict (Ioc (0 : ℝ) α)) {a} = 0
      have hms : MeasurableSet ({a} : Set ℝ) :=
        MeasurableSingletonClass.measurableSet_singleton a
      rw [Measure.restrict_apply₀ hms.nullMeasurableSet]
      exact measure_mono_null Set.inter_subset_left (measure_singleton a)
    have h_ae_zero : (fun t : ℝ ↦ f' (α - t)) =ᵐ[volume.restrict (Ioc 0 α)] 0 := by
      rcases le_or_gt α y₀ with hαy | hyα
      · have h_int0 : ∫ t in Ioc (0 : ℝ) α, t * Real.exp (-ν₁ * t) * f' (α - t) = 0 := by
          rw [← intervalIntegral.integral_of_le hα.le]; exact hq'1
        have h_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) α)]
            fun t : ℝ ↦ t * Real.exp (-ν₁ * t) * f' (α - t) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae_ne α] with t ht hne_α
          have ht_lt : t < α := lt_of_le_of_ne ht.2 hne_α
          have h1 : 0 ≤ f' (α - t) :=
            hpos (α - t) ⟨sub_pos.mpr ht_lt, by linarith [ht.1]⟩
          exact mul_nonneg (mul_nonneg ht.1.le (Real.exp_pos _).le) h1
        have h_intble : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-ν₁ * t) * f' (α - t))
            (Ioc 0 α) volume :=
          (by fun_prop : Continuous fun t : ℝ ↦
            t * Real.exp (-ν₁ * t) * f' (α - t)).integrableOn_Ioc
        have h_ae := (integral_eq_zero_iff_of_nonneg_ae h_nn h_intble).mp h_int0
        filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae] with t ht ht0
        dsimp at ht0 ⊢
        rcases mul_eq_zero.mp ht0 with ht_exp | hft
        · rcases mul_eq_zero.mp ht_exp with rfl | hexp
          · exact absurd ht.1 (lt_irrefl 0)
          · exact absurd hexp (Real.exp_pos _).ne'
        · exact hft
      · let t₀ : ℝ := α - y₀
        let Δ : ℝ → ℝ := fun t ↦
          t * (Real.exp (ν₁ * (t₀ - t)) - Real.exp (ν₂ * (t₀ - t))) * f' (α - t)
        have h_int_eq : ∫ t in (0 : ℝ)..α, Δ t =
            Real.exp (ν₁ * t₀) * ψ' ν₁ - Real.exp (ν₂ * t₀) * ψ' ν₂ := by
          have h1 : Real.exp (ν₁ * t₀) * ψ' ν₁ =
              ∫ t in (0 : ℝ)..α, t * Real.exp (ν₁ * (t₀ - t)) * f' (α - t) := by
            dsimp [ψ']
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            have hexp : Real.exp (ν₁ * t₀) * Real.exp (-ν₁ * t) =
                Real.exp (ν₁ * (t₀ - t)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (ν₁ * t₀) * (t * Real.exp (-ν₁ * t) * f' (α - t))
                = t * (Real.exp (ν₁ * t₀) * Real.exp (-ν₁ * t)) * f' (α - t) := by ring
              _ = t * Real.exp (ν₁ * (t₀ - t)) * f' (α - t) := by rw [hexp]
          have h2 : Real.exp (ν₂ * t₀) * ψ' ν₂ =
              ∫ t in (0 : ℝ)..α, t * Real.exp (ν₂ * (t₀ - t)) * f' (α - t) := by
            dsimp [ψ']
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            have hexp : Real.exp (ν₂ * t₀) * Real.exp (-ν₂ * t) =
                Real.exp (ν₂ * (t₀ - t)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (ν₂ * t₀) * (t * Real.exp (-ν₂ * t) * f' (α - t))
                = t * (Real.exp (ν₂ * t₀) * Real.exp (-ν₂ * t)) * f' (α - t) := by ring
              _ = t * Real.exp (ν₂ * (t₀ - t)) * f' (α - t) := by rw [hexp]
          rw [h1, h2, ← intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun t : ℝ ↦
              t * Real.exp (ν₁ * (t₀ - t)) * f' (α - t)).intervalIntegrable 0 α)
            ((by fun_prop : Continuous fun t : ℝ ↦
              t * Real.exp (ν₂ * (t₀ - t)) * f' (α - t)).intervalIntegrable 0 α)]
          exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [Δ]; ring
        have h_int0 : ∫ t in Ioc (0 : ℝ) α, Δ t = 0 := by
          rw [← intervalIntegral.integral_of_le hα.le, h_int_eq, hq'1, hq'2]; ring
        have h_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) α)] Δ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae_ne α, h_ae_ne t₀] with
            t ht hne_α hne_t
          dsimp [Δ]
          rcases lt_or_gt_of_ne hne_t with htt | htt
          · have hdiff : Real.exp (ν₁ * (t₀ - t)) - Real.exp (ν₂ * (t₀ - t)) ≤ 0 := by
              have : ν₁ * (t₀ - t) ≤ ν₂ * (t₀ - t) :=
                mul_le_mul_of_nonneg_right hν₁₂.le (sub_nonneg.mpr htt.le)
              linarith [Real.exp_le_exp.mpr this]
            have hf_np : f' (α - t) ≤ 0 :=
              hneg (α - t) (mem_Ioi.mpr (by dsimp [t₀] at htt; linarith))
            exact mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos ht.1.le hdiff) hf_np
          · have hdiff : 0 ≤ Real.exp (ν₁ * (t₀ - t)) - Real.exp (ν₂ * (t₀ - t)) := by
              have : ν₂ * (t₀ - t) ≤ ν₁ * (t₀ - t) :=
                mul_le_mul_of_nonpos_right hν₁₂.le (by linarith)
              linarith [Real.exp_le_exp.mpr this]
            have ht_lt : t < α := lt_of_le_of_ne ht.2 hne_α
            have hf_nn : 0 ≤ f' (α - t) :=
              hpos (α - t) ⟨sub_pos.mpr ht_lt, by dsimp [t₀] at htt; linarith⟩
            exact mul_nonneg (mul_nonneg ht.1.le hdiff) hf_nn
        have h_intble : IntegrableOn Δ (Ioc 0 α) volume :=
          (by fun_prop : Continuous Δ).integrableOn_Ioc
        have h_ae := (integral_eq_zero_iff_of_nonneg_ae h_nn h_intble).mp h_int0
        filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae, h_ae_ne t₀] with t ht ht0 hne_t
        dsimp [Δ] at ht0 ⊢
        rcases mul_eq_zero.mp ht0 with ht_diff | hft
        · rcases mul_eq_zero.mp ht_diff with rfl | hdiff
          · exact absurd ht.1 (lt_irrefl 0)
          · have harg_ne : ν₁ * (t₀ - t) ≠ ν₂ * (t₀ - t) := by
              intro heq
              have : (ν₁ - ν₂) * (t₀ - t) = 0 := by linarith
              rcases mul_eq_zero.mp this with h1 | h2
              · linarith
              · exact hne_t (by linarith)
            exact absurd (Real.exp_injective (sub_eq_zero.mp hdiff)) harg_ne
        · exact hft
    have h_int_f' : ∫ y in (0 : ℝ)..α, f' y = 0 := by
      have hcomp : ∫ y in (0 : ℝ)..α, f' y = ∫ t in (0 : ℝ)..α, f' (α - t) := by
        have h1 := (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := α) f' α).symm
        simp only [sub_self, sub_zero] at h1
        exact h1
      rw [hcomp, intervalIntegral.integral_of_le hα.le, integral_congr_ae h_ae_zero]
      simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hf_deriv y) (hf'_cont.intervalIntegrable 0 α)
    linarith [hf0, hfα_pos]
  have hμ_lt1 : 1 / v₃ < 1 / v₂ := one_div_lt_one_div_of_lt (hv₁.trans h12) h23
  have hμ_lt2 : 1 / v₂ < 1 / v₁ := one_div_lt_one_div_of_lt hv₁ h12
  have hq3 : ψ (1 / v₃) = C := by
    simpa [ψ, expKernelPhi, f, f', div_eq_mul_inv, mul_comm] using hC3
  have hq2 : ψ (1 / v₂) = C := by
    simpa [ψ, expKernelPhi, f, f', div_eq_mul_inv, mul_comm] using hC2
  have hq1 : ψ (1 / v₁) = C := by
    simpa [ψ, expKernelPhi, f, f', div_eq_mul_inv, mul_comm] using hC1
  exact hψ_at_most_two (one_div_pos.mpr (hv₁.trans (h12.trans h23))) hμ_lt1 hμ_lt2 hq3 hq2 hq1

/-! ### 2. Splitting inequality and two-value maximizer structure -/

private lemma twoExpCDF_split_gt {t b ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hεb : ε < b)
    (htb : t < 3 * (b - ε)) :
    (b + ε) * Real.exp (-t / (b + ε)) - (b - ε) * Real.exp (-t / (b - ε)) <
      2 * ε * ((1 + t / b) * Real.exp (-t / b)) := by
  let φ : ℝ → ℝ := fun v ↦ v * Real.exp (-t / v)
  let φ₁ : ℝ → ℝ := fun v ↦ (1 + t / v) * Real.exp (-t / v)
  let φ₂ : ℝ → ℝ := fun v ↦ (t ^ 2 / v ^ 3) * Real.exp (-t / v)
  let φ₃ : ℝ → ℝ := fun v ↦ (t ^ 2 / v ^ 5) * (t - 3 * v) * Real.exp (-t / v)
  have h_inv_t : ∀ v : ℝ, v ≠ 0 →
      HasDerivAt (fun x : ℝ ↦ -t / x) (t / v ^ 2) v := fun v hv0 ↦ by
    have h1 := (hasDerivAt_inv hv0).const_mul (-t)
    have hfn : (fun x : ℝ ↦ -t / x) = fun x : ℝ ↦ (-t) * x⁻¹ := by
      ext x; rw [div_eq_mul_inv]
    rw [hfn]; refine h1.congr_deriv ?_; field_simp
  have hφ : ∀ v : ℝ, 0 < v → HasDerivAt φ (φ₁ v) v := fun v hv ↦ by
    exact ((hasDerivAt_id' v).fun_mul (h_inv_t v hv.ne').exp).congr_deriv
      (by dsimp [φ₁]; field_simp [hv.ne'])
  have hφ₁ : ∀ v : ℝ, 0 < v → HasDerivAt φ₁ (φ₂ v) v := fun v hv ↦ by
    have hv0 : v ≠ 0 := hv.ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + t / x) (-t / v ^ 2) v := by
      have h2a := (hasDerivAt_inv hv0).const_mul t
      have hfn : (fun x : ℝ ↦ 1 + t / x) = fun x : ℝ ↦ 1 + t * x⁻¹ := by
        ext x; rw [div_eq_mul_inv]
      rw [hfn]; exact ((hasDerivAt_const v (1 : ℝ)).fun_add h2a).congr_deriv (by field_simp; ring)
    exact (h2.fun_mul (h_inv_t v hv0).exp).congr_deriv (by dsimp [φ₂]; field_simp; ring)
  have hφ₂ : ∀ v : ℝ, 0 < v → HasDerivAt φ₂ (φ₃ v) v := fun v hv ↦ by
    have hv0 : v ≠ 0 := hv.ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ t ^ 2 / x ^ 3) (-3 * t ^ 2 / v ^ 4) v := by
      have ha := ((hasDerivAt_pow 3 v).inv (pow_ne_zero 3 hv0)).const_mul (t ^ 2)
      have hfn : (fun x : ℝ ↦ t ^ 2 / x ^ 3) = fun x : ℝ ↦ t ^ 2 * (x ^ 3)⁻¹ := by
        ext x; rw [div_eq_mul_inv]
      rw [hfn]; exact ha.congr_deriv (by field_simp; ring)
    exact (h2.fun_mul (h_inv_t v hv0).exp).congr_deriv (by dsimp [φ₃]; field_simp; ring)
  have hφ₂_anti : StrictAntiOn φ₂ (Icc (b - ε) (b + ε)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · intro v hv; exact (hφ₂ v (by linarith [hv.1, hεb])).continuousAt.continuousWithinAt
    · intro v hv
      have hv' : v ∈ Ioo (b - ε) (b + ε) := by simpa [interior_Icc] using hv
      have hv0 : 0 < v := by linarith [hv'.1, hεb]
      rw [(hφ₂ v hv0).deriv]; dsimp [φ₃]
      have hneg : t - 3 * v < 0 := by linarith [hv'.1]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) (Real.exp_pos _)
  let k : ℝ → ℝ := fun r ↦ φ (b + r) - φ (b - r) - 2 * r * φ₁ b
  let k₁ : ℝ → ℝ := fun r ↦ φ₁ (b + r) + φ₁ (b - r) - 2 * φ₁ b
  have hk_deriv : ∀ r ∈ Icc (0 : ℝ) ε, HasDerivAt k (k₁ r) r := fun r hr ↦ by
    have hA := (hφ (b + r) (by linarith [hr.1, hεb])).comp r ((hasDerivAt_id' r).const_add b)
    have hB := (hφ (b - r) (by linarith [hr.2, hεb])).comp r
      ((hasDerivAt_const r b).fun_sub (hasDerivAt_id' r))
    have hC := ((hasDerivAt_id' r).const_mul (2 : ℝ)).mul_const (φ₁ b)
    exact ((hA.fun_sub hB).fun_sub hC).congr_deriv (by dsimp [k₁]; ring)
  have hk₁_deriv : ∀ r ∈ Ioo (0 : ℝ) ε, HasDerivAt k₁ (φ₂ (b + r) - φ₂ (b - r)) r := fun r hr ↦ by
    have hA := (hφ₁ (b + r) (by linarith [hr.1, hεb])).comp r ((hasDerivAt_id' r).const_add b)
    have hB := (hφ₁ (b - r) (by linarith [hr.2, hεb])).comp r
      ((hasDerivAt_const r b).fun_sub (hasDerivAt_id' r))
    exact ((hA.fun_add hB).fun_sub (hasDerivAt_const r (2 * φ₁ b))).congr_deriv (by ring)
  have hk₁_anti : StrictAntiOn k₁ (Icc (0 : ℝ) ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · intro r hr
      have hA := ((hφ₁ (b + r) (by linarith [hr.1, hεb])).continuousAt.comp
        (continuousAt_const.add continuousAt_id))
      have hB := ((hφ₁ (b - r) (by linarith [hr.2, hεb])).continuousAt.comp
        (continuousAt_const.sub continuousAt_id))
      exact ((hA.add hB).sub continuousAt_const).continuousWithinAt
    · intro r hr
      have hr' : r ∈ Ioo (0 : ℝ) ε := by simpa [interior_Icc] using hr
      rw [(hk₁_deriv r hr').deriv]
      have hlt : φ₂ (b + r) < φ₂ (b - r) :=
        hφ₂_anti ⟨by linarith [hr'.2], by linarith [hr'.1, hr'.2]⟩
          ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ (by linarith [hr'.1])
      linarith
  have hk_anti : StrictAntiOn k (Icc (0 : ℝ) ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun r hr ↦ (hk_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    have hr' : r ∈ Ioo (0 : ℝ) ε := by simpa [interior_Icc] using hr
    rw [(hk_deriv r (interior_subset hr)).deriv]
    have hk₁0 : k₁ 0 = 0 := by simp [k₁]; ring
    rw [← hk₁0]
    exact hk₁_anti ⟨le_rfl, hε0.le⟩ (interior_subset hr) hr'.1
  have hk0 : k 0 = 0 := by simp [k]
  have hkε := hk_anti ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0
  rw [hk0] at hkε
  dsimp [k, φ, φ₁] at hkε
  linarith

private lemma expKernelPhi_perm {ws₁ ws₂ : List ℝ} (hp : ws₁.Perm ws₂)
    (hws₁ : ∀ w ∈ ws₁, 0 < w) {α : ℝ} (hα : 0 ≤ α) (v : ℝ) :
    expKernelPhi ws₁ α v = expKernelPhi ws₂ α v := by
  dsimp [expKernelPhi]
  rw [weightedExpPDF_perm hp hws₁ hα]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht_mem : t ∈ Icc 0 α := by rwa [uIcc_of_le hα] at ht
  rw [weightedExpPDFDeriv_perm hp hws₁ (sub_nonneg.mpr ht_mem.2)]

private lemma pair_perm_equiv {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p q : Fin n} (hpq : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin n), σ 0 = p ∧ σ 1 = q := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap 0 p
  let σ : Equiv.Perm (Fin n) := (Equiv.swap (1 : Fin n) (τ.symm q)).trans τ
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
  have h0q : (0 : Fin n) ≠ τ.symm q := by
    intro h
    have : p = q := by calc p = τ 0 := (Equiv.swap_apply_left 0 p).symm
      _ = τ (τ.symm q) := by rw [← h]
      _ = q := τ.apply_symm_apply q
    exact hpq this
  refine ⟨σ, ?_, ?_⟩
  · dsimp only [σ]
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h01 h0q]
    exact Equiv.swap_apply_left 0 p
  · dsimp only [σ]
    rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

private lemma measureReal_sum_list_eq_of_eq_ofFn {n : ℕ} (τ : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) (ws : List ℝ) (hws : ws = List.ofFn (u ∘ τ)) (α : ℝ) :
    (Measure.pi fun _ : Fin ws.length ↦ expMeasure 1).real {x | ∑ i, ws[i] * x i ≤ α} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, u i * x i ≤ α} := by
  subst hws
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hlen : (List.ofFn (u ∘ τ)).length = n := List.length_ofFn
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (finCongr hlen)
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin (List.ofFn (u ∘ τ)).length ↦ expMeasure 1)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) :=
    measurePreserving_piCongrLeft (fun _ ↦ expMeasure 1) (finCongr hlen)
  have hpre : {x : Fin (List.ofFn (u ∘ τ)).length → ℝ |
      ∑ i, (List.ofFn (u ∘ τ))[i] * x i ≤ α} =
      e ⁻¹' {y : Fin n → ℝ | ∑ j, u (τ j) * y j ≤ α} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage]
    have hsum : ∑ j : Fin n, u (τ j) * (e x) j =
        ∑ i : Fin (List.ofFn (u ∘ τ)).length, (List.ofFn (u ∘ τ))[i] * x i := by
      refine (Fintype.sum_equiv (finCongr hlen) (fun i ↦ (List.ofFn (u ∘ τ))[i] * x i)
        (fun j ↦ u (τ j) * (e x) j) fun i ↦ ?_).symm
      have hex : (e x) (finCongr hlen i) = x i := by
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      rw [hex]
      congr 1
      change (List.ofFn (u ∘ τ))[i.val] = u (τ (finCongr hlen i))
      rw [List.getElem_ofFn]
      rfl
    rw [hsum]
  have hms : MeasurableSet {y : Fin n → ℝ | ∑ j, u (τ j) * y j ≤ α} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).const_mul _) measurable_const
  rw [hpre, hmp.measureReal_preimage hms.nullMeasurableSet,
    measureReal_sum_weighted_exp_comp_equiv τ u α]

/-- At an interior strictly positive simplex maximizer `w` (`3 ≤ n`, `α > 0`), the variational
kernel `expKernelPhi (List.ofFn w) α` takes the same value at every coordinate `w p = w q`. -/
theorem expKernelPhi_eq_of_isMaxOn {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {w : Fin n → ℝ} (hw_mem : w ∈ {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})
    (hw_max : IsMaxOn (fun u : Fin n → ℝ ↦
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, u i * x i ≤ α})
      {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} w)
    (hw_pos : ∀ i, 0 < w i) {p q : Fin n} (hpq : p ≠ q) :
    expKernelPhi (List.ofFn w) α (w p) = expKernelPhi (List.ofFn w) α (w q) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσ0, hσ1⟩ := pair_perm_equiv (by omega) hpq
  let ws_rest : List ℝ := List.ofFn fun k : Fin (n - 2) ↦ w (σ ⟨k.val + 2, by omega⟩)
  have hne_rest : ws_rest ≠ [] := by
    rw [← List.length_pos_iff]; simp [ws_rest]; omega
  have hws_rest : ∀ v ∈ ws_rest, 0 < v := fun v hv ↦ by
    rcases List.mem_ofFn.mp hv with ⟨k, rfl⟩; exact hw_pos _
  have hone : (⟨1, by omega⟩ : Fin n) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
  have hlist_eq : ∀ u : Fin n → ℝ, List.ofFn (u ∘ σ) =
      u p :: u q :: List.ofFn fun k : Fin (n - 2) ↦ u (σ ⟨k.val + 2, by omega⟩) := fun u ↦ by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    rcases i with _ | _ | k
    · simpa [Fin.ext_iff] using congrArg u hσ0
    · simpa [hone] using congrArg u hσ1
    · simp
  let σ' : Equiv.Perm (Fin n) := (Equiv.swap (0 : Fin n) (1 : Fin n)).trans σ
  have hσ'0 : σ' 0 = q := by
    dsimp only [σ']
    rw [Equiv.trans_apply, Equiv.swap_apply_left, hσ1]
  have hσ'1 : σ' 1 = p := by
    dsimp only [σ']
    rw [Equiv.trans_apply, Equiv.swap_apply_right, hσ0]
  have hlist_eq' : ∀ u : Fin n → ℝ, List.ofFn (u ∘ σ') =
      u q :: u p :: List.ofFn fun k : Fin (n - 2) ↦ u (σ ⟨k.val + 2, by omega⟩) := fun u ↦ by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_ofFn] at hi₁
    rcases i with _ | _ | k
    · simpa [Fin.ext_iff] using congrArg u hσ'0
    · simpa [hone] using congrArg u hσ'1
    · have hne0 : (⟨k + 1 + 1, by omega⟩ : Fin n) ≠ 0 := by
        intro h; have hval := congrArg Fin.val h; simp at hval
      have hne1 : (⟨k + 1 + 1, by omega⟩ : Fin n) ≠ 1 := by
        intro h; have hval := congrArg Fin.val h
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
      simp only [List.getElem_ofFn, List.getElem_cons_succ, Function.comp_apply]
      dsimp only [σ']
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  have hperm_pq : (w p :: w q :: ws_rest).Perm (List.ofFn w) := by
    rw [← hlist_eq w]; exact Equiv.Perm.ofFn_comp_perm σ w
  have hperm_qp : (w q :: w p :: ws_rest).Perm (List.ofFn w) :=
    (List.Perm.swap (w p) (w q) ws_rest).trans hperm_pq
  let g := weightedExpPDF ws_rest
  have hg_cont : Continuous g := continuous_weightedExpPDF ws_rest
  let u : ℝ → ℝ → ℝ → Fin n → ℝ := fun a b t ↦
    Function.update (Function.update w p (w p + a * t)) q (w q + b * t)
  have hu_rest : ∀ a b t : ℝ,
      List.ofFn (fun k : Fin (n - 2) ↦ u a b t (σ ⟨k.val + 2, by omega⟩)) = ws_rest :=
    fun a b t ↦ by
      refine List.ext_getElem (by simp [ws_rest]) fun k hk₁ hk₂ ↦ ?_
      simp only [List.length_ofFn] at hk₁
      have hk0 : σ ⟨k + 2, by omega⟩ ≠ p := by
        intro h
        have hval := congrArg Fin.val (σ.injective (h.trans hσ0.symm))
        simp at hval
      have hk1 : σ ⟨k + 2, by omega⟩ ≠ q := by
        intro h
        have hval := congrArg Fin.val (σ.injective (h.trans hσ1.symm))
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
      simp [u, ws_rest, hk0, hk1]
  have hup_val : ∀ a b t : ℝ, u a b t p = w p + a * t := fun a b t ↦ by simp [u, hpq]
  have huq_val : ∀ a b t : ℝ, u a b t q = w q + b * t := fun a b t ↦ by simp [u]
  let F_cdf : (Fin n → ℝ) → ℝ := fun v ↦
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, v i * x i ≤ α}
  have hK_eq : ∀ {a b t : ℝ}, 0 < w p + a * t → 0 < w q + b * t →
      twoWeightK g α (w p + a * t) (w q + b * t) = F_cdf (u a b t) := by
    intro a b t hup huq
    have hof : ((w p + a * t) :: (w q + b * t) :: ws_rest) = List.ofFn ((u a b t) ∘ σ) := by
      rw [hlist_eq, hu_rest, hup_val, huq_val]
    dsimp only [F_cdf]
    rw [← measureReal_sum_list_eq_of_eq_ofFn σ (u a b t) _ hof α]
    exact (measureReal_sum_list_eq_double_integral hup huq hne_rest hws_rest hα.le).symm
  let r₀ : ℝ := min (w p) (w q) / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min (hw_pos p) (hw_pos q))
  have hr_pos_p : ∀ {t : ℝ}, t ∈ Ioo (-r₀) r₀ → 0 < w p + 1 * t := fun {t} ht ↦ by
    dsimp only [r₀] at ht
    linarith [ht.1, min_le_left (w p) (w q), hw_pos p]
  have hr_pos_q : ∀ {t : ℝ}, t ∈ Ioo (-r₀) r₀ → 0 < w q + 1 * t := fun {t} ht ↦ by
    dsimp only [r₀] at ht
    linarith [ht.1, min_le_right (w p) (w q), hw_pos q]
  have hr_pos_qm : ∀ {t : ℝ}, t ∈ Ioo (-r₀) r₀ → 0 < w q + (-1) * t := fun {t} ht ↦ by
    dsimp only [r₀] at ht
    linarith [ht.2, min_le_right (w p) (w q), hw_pos q]
  let I₁ : ℝ := ∫ z in (0 : ℝ)..α,
    (((w p) ^ 2)⁻¹ * (z / (w p) - 1) * Real.exp (-z / (w p))) * twoWeightJ g α (w q) z
  let I₂ : ℝ := ∫ z in (0 : ℝ)..α,
    ((w p)⁻¹ * Real.exp (-z / (w p))) * twoWeightJv g α (w q) z
  have h_loc_max :
      IsLocalMax (fun t : ℝ ↦ twoWeightK g α (w p + 1 * t) (w q + (-1) * t)) 0 := by
    refine Filter.eventually_of_mem ((isOpen_Ioo (a := -r₀) (b := r₀)).mem_nhds
      ⟨by linarith, hr₀⟩) fun t ht ↦ ?_
    dsimp only
    have hup := hr_pos_p ht
    have huq := hr_pos_qm ht
    rw [hK_eq hup huq]
    have hzero : twoWeightK g α (w p + 1 * 0) (w q + (-1) * 0) = F_cdf w := by
      have h0 : u 1 (-1) 0 = w := by
        ext i; by_cases hiq : i = q <;> by_cases hip : i = p <;> simp [u, hiq, hip]
      rw [hK_eq (by simpa using hw_pos p) (by simpa using hw_pos q), h0]
    rw [hzero]
    refine hw_max ⟨fun i ↦ ?_, ?_⟩
    · by_cases hiq : i = q
      · rw [hiq]; simpa [u] using huq.le
      · by_cases hip : i = p
        · rw [hip]; simpa [u, hpq] using hup.le
        · simp [u, hiq, hip, (hw_pos i).le]
    · have hu_diff : u 1 (-1) t =
          fun i ↦ w i + (if i = p then t else 0) + (if i = q then -t else 0) := by
        ext i
        by_cases hiq : i = q <;> by_cases hip : i = p <;> simp [u, hiq, hip, hpq, hpq.symm]
      rw [hu_diff]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hw_mem.2]
  have hd_1m1 := hasDerivAt_twoWeightK_param hg_cont hα.le (hw_pos p) (hw_pos q) 1 (-1)
  have hI1_eq_I2 : I₁ = I₂ := by
    have h0 := h_loc_max.hasDerivAt_eq_zero hd_1m1
    change 1 * I₁ + (-1) * I₂ = 0 at h0
    linarith
  have h10_ev : (fun t : ℝ ↦ twoWeightK g α (w p + 1 * t) (w q + 0 * t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ ∫ y in (0 : ℝ)..α, (1 - Real.exp (-(α - y) / (w p + t))) *
        weightedExpPDF (w q :: ws_rest) y := by
    filter_upwards [(isOpen_Ioo (a := -r₀) (b := r₀)).mem_nhds ⟨by linarith, hr₀⟩] with t ht
    have hup := hr_pos_p ht
    have huq : 0 < w q + 0 * t := by simpa using hw_pos q
    have hof : (w q :: (w p + t) :: ws_rest) = List.ofFn ((u 1 0 t) ∘ σ') := by
      rw [hlist_eq', hu_rest, hup_val, huq_val]; simp
    rw [hK_eq hup huq]
    dsimp only [F_cdf]
    rw [← measureReal_sum_list_eq_of_eq_ofFn σ' (u 1 0 t) _ hof α]
    have hpt : 0 < w p + t := by simpa using hup
    exact measureReal_sum_list_eq_add_conv (hw_pos q) hpt hws_rest hα.le
  have h_tail_q : ∀ v ∈ w q :: ws_rest, 0 < v := fun v hv ↦ by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hw_pos q
    · exact hws_rest v hv'
  have hd_10_rhs : HasDerivAt
      (fun t : ℝ ↦ ∫ y in (0 : ℝ)..α, (1 - Real.exp (-(α - y) / (w p + t))) *
        weightedExpPDF (w q :: ws_rest) y)
      (-expKernelPhi (w p :: w q :: ws_rest) α (w p)) 0 := by
    have hpt0 : HasDerivAt
        (fun v : ℝ ↦ ∫ y in (0 : ℝ)..α, (1 - Real.exp (-(α - y) / v)) *
          weightedExpPDF (w q :: ws_rest) y)
        (-expKernelPhi (w p :: w q :: ws_rest) α (w p)) (w p + 0) := by
      rw [add_zero]
      exact hasDerivAt_oneWeightCDF (hw_pos p) (List.cons_ne_nil _ _) h_tail_q hα.le
    exact (hpt0.comp 0 ((hasDerivAt_id' 0).const_add (w p))).congr_deriv (mul_one _)
  have hd_10_lhs := hd_10_rhs.congr_of_eventuallyEq h10_ev
  have hd_10_k := hasDerivAt_twoWeightK_param hg_cont hα.le (hw_pos p) (hw_pos q) 1 0
  have hI1_phi : I₁ = -expKernelPhi (List.ofFn w) α (w p) := by
    have heq := hd_10_k.unique hd_10_lhs
    have hperm_lhs : expKernelPhi (w p :: w q :: ws_rest) α (w p) =
        expKernelPhi (List.ofFn w) α (w p) :=
      expKernelPhi_perm hperm_pq (fun v hv ↦ by
        rcases List.mem_cons.mp hv with rfl | hv1
        · exact hw_pos p
        · exact h_tail_q v hv1) hα.le (w p)
    change 1 * I₁ + 0 * I₂ = -expKernelPhi (w p :: w q :: ws_rest) α (w p) at heq
    linarith [hperm_lhs]
  have h01_ev : (fun t : ℝ ↦ twoWeightK g α (w p + 0 * t) (w q + 1 * t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ ∫ y in (0 : ℝ)..α, (1 - Real.exp (-(α - y) / (w q + t))) *
        weightedExpPDF (w p :: ws_rest) y := by
    filter_upwards [(isOpen_Ioo (a := -r₀) (b := r₀)).mem_nhds ⟨by linarith, hr₀⟩] with t ht
    have hup : 0 < w p + 0 * t := by simpa using hw_pos p
    have huq := hr_pos_q ht
    have hof : (w p :: (w q + t) :: ws_rest) = List.ofFn ((u 0 1 t) ∘ σ) := by
      rw [hlist_eq, hu_rest, hup_val, huq_val]; simp
    rw [hK_eq hup huq]
    dsimp only [F_cdf]
    rw [← measureReal_sum_list_eq_of_eq_ofFn σ (u 0 1 t) _ hof α]
    have hqt : 0 < w q + t := by simpa using huq
    exact measureReal_sum_list_eq_add_conv (hw_pos p) hqt hws_rest hα.le
  have h_tail_p : ∀ v ∈ w p :: ws_rest, 0 < v := fun v hv ↦ by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hw_pos p
    · exact hws_rest v hv'
  have hd_01_rhs : HasDerivAt
      (fun t : ℝ ↦ ∫ y in (0 : ℝ)..α, (1 - Real.exp (-(α - y) / (w q + t))) *
        weightedExpPDF (w p :: ws_rest) y)
      (-expKernelPhi (w q :: w p :: ws_rest) α (w q)) 0 := by
    have hpt0 : HasDerivAt
        (fun v : ℝ ↦ ∫ y in (0 : ℝ)..α, (1 - Real.exp (-(α - y) / v)) *
          weightedExpPDF (w p :: ws_rest) y)
        (-expKernelPhi (w q :: w p :: ws_rest) α (w q)) (w q + 0) := by
      rw [add_zero]
      exact hasDerivAt_oneWeightCDF (hw_pos q) (List.cons_ne_nil _ _) h_tail_p hα.le
    exact (hpt0.comp 0 ((hasDerivAt_id' 0).const_add (w q))).congr_deriv (mul_one _)
  have hd_01_lhs := hd_01_rhs.congr_of_eventuallyEq h01_ev
  have hd_01_k := hasDerivAt_twoWeightK_param hg_cont hα.le (hw_pos p) (hw_pos q) 0 1
  have hI2_phi : I₂ = -expKernelPhi (List.ofFn w) α (w q) := by
    have heq := hd_01_k.unique hd_01_lhs
    have hperm_lhs : expKernelPhi (w q :: w p :: ws_rest) α (w q) =
        expKernelPhi (List.ofFn w) α (w q) :=
      expKernelPhi_perm hperm_qp (fun v hv ↦ by
        rcases List.mem_cons.mp hv with rfl | hv1
        · exact hw_pos q
        · exact h_tail_p v hv1) hα.le (w q)
    change 0 * I₁ + 1 * I₂ = -expKernelPhi (w q :: w p :: ws_rest) α (w q) at heq
    linarith [hperm_lhs]
  linarith

/-- For `2 ≤ n` and `0 < α ≤ 1 / 2`, if a simplex maximizer `w` of `u ↦ P(∑ i, u i * E_i ≤ α)`
has strictly positive coordinates with `max_i w_i > 1 / 5`, then `w` takes a unique maximum value
`b > 1 / 5` at one coordinate `iMax` and a common value `a ∈ (0, b)` at all remaining `n - 1`
coordinates. -/
theorem exists_two_val_maximizer_weighted_exp {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα_pos : 0 < α)
    (hα_half : α ≤ 1 / 2) {w : Fin n → ℝ}
    (hw_mem : w ∈ {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})
    (hw_max : IsMaxOn (fun u : Fin n → ℝ ↦
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, u i * x i ≤ α})
      {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} w)
    (hw_pos : ∀ i, 0 < w i) (hw_gt : ∃ i, (1 / 5 : ℝ) < w i) :
    ∃ (iMax : Fin n) (a b : ℝ), 0 < a ∧ a < b ∧ b < 1 ∧
      b + ((n - 1 : ℕ) : ℝ) * a = 1 ∧ (1 / 5 : ℝ) < b ∧
      ∀ j : Fin n, w j = if j = iMax then b else a := by
  have : NeZero n := ⟨by omega⟩
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' hne_univ w
  let b : ℝ := w iMax
  have hw_le_b : ∀ j : Fin n, w j ≤ b := fun j ↦
    (Finset.le_sup' w (Finset.mem_univ j)).trans_eq hiMax
  have hb_gt : (1 / 5 : ℝ) < b := by
    obtain ⟨i₀, hi₀⟩ := hw_gt
    exact hi₀.trans_le (hw_le_b i₀)
  have hb_pos : 0 < b := hw_pos iMax
  have hj₀_ex : ∃ j₀ : Fin n, j₀ ≠ iMax := by
    by_cases h0 : (0 : Fin n) = iMax
    · refine ⟨1, ?_⟩
      intro h
      have hval := congrArg Fin.val (h.trans h0.symm)
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
    · exact ⟨0, h0⟩
  obtain ⟨j₀, hj₀_ne⟩ := hj₀_ex
  have hb_lt1 : b < 1 := by
    have hle : b + w j₀ ≤ ∑ i : Fin n, w i :=
      Finset.add_le_sum (s := Finset.univ) (f := w) (fun i _ ↦ (hw_pos i).le)
        (Finset.mem_univ iMax) (Finset.mem_univ j₀) hj₀_ne.symm
    linarith [hw_pos j₀, hw_mem.2]
  have h_strict_lt : ∀ q : Fin n, q ≠ iMax → w q < b := by
    intro q hq_ne
    by_contra h_ge
    push Not at h_ge
    have hwq_eq : w q = b := le_antisymm (hw_le_b q) h_ge
    let p := iMax
    have hpq : p ≠ q := hq_ne.symm
    have hα_lt_3b : α < 3 * b := by linarith
    let ε : ℝ := (3 * b - α) / 6
    have hε0 : 0 < ε := by dsimp [ε]; linarith
    have hεb : ε < b := by dsimp [ε]; linarith
    have hα_lt_3be : α < 3 * (b - ε) := by dsimp [ε]; linarith
    let u : Fin n → ℝ := Function.update (Function.update w p (b + ε)) q (b - ε)
    have hu_diff : u = fun i ↦ w i + (if i = p then ε else 0) + (if i = q then -ε else 0) := by
      ext i
      by_cases hiq : i = q <;> by_cases hip : i = p <;>
        simp [u, hiq, hip, hpq, hpq.symm, hwq_eq, b] <;> ring
    have hu_mem : u ∈ {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [hu_diff]
        by_cases hiq : i = q
        · rw [hiq]; simp [hpq.symm, hwq_eq, b]; linarith
        · by_cases hip : i = p
          · rw [hip]; simp [hpq]; linarith [hw_pos p]
          · simp [hiq, hip, (hw_pos i).le]
      · rw [hu_diff]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith [hw_mem.2]
    have hswap_t : ∀ t : ℝ,
        (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
          {x | ∑ i, ![b + ε, b - ε] i * x i ≤ t} =
        (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
          {x | ∑ i, ![b - ε, b + ε] i * x i ≤ t} := fun t ↦ by
      have heq : {x : Fin 2 → ℝ | ∑ i, ![b + ε, b - ε] i * x i ≤ t} =
          {x : Fin 2 → ℝ | ∑ i, ![b - ε, b + ε] (Equiv.swap 0 1 i) * x i ≤ t} := by
        ext x; simp [Fin.sum_univ_two]
      rw [heq, measureReal_sum_weighted_exp_comp_equiv (Equiv.swap 0 1) ![b - ε, b + ε] t]
    have h_two_gt : ∀ {t : ℝ}, 0 < t → t ≤ α →
        (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![b, b] i * x i ≤ t} <
          (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
            {x | ∑ i, ![b + ε, b - ε] i * x i ≤ t} := fun {t} ht htα ↦ by
      rw [hswap_t t, measureReal_two_exp_eq_self hb_pos ht.le,
        measureReal_two_exp_eq_of_lt (by linarith) (by linarith) ht.le]
      have hdiff_eq : (b + ε) - (b - ε) = 2 * ε := by ring
      rw [hdiff_eq]
      have hsplit := twoExpCDF_split_gt ht hε0 hεb (htα.trans_lt hα_lt_3be)
      have hdiv : ((1 + t / b) * Real.exp (-t / b)) >
          ((b + ε) * Real.exp (-t / (b + ε)) - (b - ε) * Real.exp (-t / (b - ε))) /
            (2 * ε) :=
        (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mpr (by linarith)
      linarith
    have h_cdf_gt :
        (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, w i * x i ≤ α} <
          (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, u i * x i ≤ α} := by
      rcases eq_or_lt_of_le hn with rfl | hn3
      · obtain ⟨σ, hσ0, hσ1⟩ := pair_perm_equiv (le_refl 2) hpq
        have hw_pair : w ∘ σ = ![b, b] := by
          ext i; fin_cases i
          · simpa [b] using congrArg w hσ0
          · simpa [hwq_eq] using congrArg w hσ1
        have hu_pair : u ∘ σ = ![b + ε, b - ε] := by
          ext i; fin_cases i
          · dsimp; rw [hσ0]; simp [u, hpq, b]
          · dsimp; rw [hσ1]; simp [u, b]
        rw [← measureReal_sum_weighted_exp_comp_equiv σ w α,
          ← measureReal_sum_weighted_exp_comp_equiv σ u α]
        change (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
            {x | ∑ i, (w ∘ σ) i * x i ≤ α} <
          (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, (u ∘ σ) i * x i ≤ α}
        rw [hw_pair, hu_pair]
        exact h_two_gt hα_pos le_rfl
      · obtain ⟨σ, hσ0, hσ1⟩ := pair_perm_equiv (by omega) hpq
        let ws_rest : List ℝ := List.ofFn fun k : Fin (n - 2) ↦ w (σ ⟨k.val + 2, by omega⟩)
        have hne_rest : ws_rest ≠ [] := by rw [← List.length_pos_iff]; simp [ws_rest]; omega
        have hws_rest : ∀ v ∈ ws_rest, 0 < v := fun v hv ↦ by
          rcases List.mem_ofFn.mp hv with ⟨k, rfl⟩; exact hw_pos _
        have hone : (⟨1, by omega⟩ : Fin n) = 1 :=
          Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
        have hlist_eq : ∀ v : Fin n → ℝ, List.ofFn (v ∘ σ) =
            v p :: v q :: List.ofFn fun k : Fin (n - 2) ↦ v (σ ⟨k.val + 2, by omega⟩) :=
          fun v ↦ by
            refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
            rcases i with _ | _ | k
            · simpa [Fin.ext_iff] using congrArg v hσ0
            · simpa [hone] using congrArg v hσ1
            · simp
        have hu_rest : List.ofFn (fun k : Fin (n - 2) ↦ u (σ ⟨k.val + 2, by omega⟩)) = ws_rest := by
          refine List.ext_getElem (by simp [ws_rest]) fun k hk₁ hk₂ ↦ ?_
          simp only [List.length_ofFn] at hk₁
          have hk0 : σ ⟨k + 2, by omega⟩ ≠ p := by
            intro h
            have hval := congrArg Fin.val (σ.injective (h.trans hσ0.symm))
            simp at hval
          have hk1 : σ ⟨k + 2, by omega⟩ ≠ q := by
            intro h
            have hval := congrArg Fin.val (σ.injective (h.trans hσ1.symm))
            simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
          simp [u, ws_rest, hk0, hk1]
        have hof_w : (b :: b :: ws_rest) = List.ofFn (w ∘ σ) := by
          rw [hlist_eq]; simp [b, p, hwq_eq, ws_rest]
        have hof_u : ((b + ε) :: (b - ε) :: ws_rest) = List.ofFn (u ∘ σ) := by
          rw [hlist_eq, hu_rest]; simp [u, hpq, b]
        rw [← measureReal_sum_list_eq_of_eq_ofFn σ w _ hof_w α,
          ← measureReal_sum_list_eq_of_eq_ofFn σ u _ hof_u α,
          measureReal_sum_list_eq_conv_two hb_pos hb_pos hne_rest hws_rest hα_pos.le,
          measureReal_sum_list_eq_conv_two (by linarith) (by linarith) hne_rest hws_rest
            hα_pos.le]
        let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ expMeasure 1
        have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
        have : IsProbabilityMeasure μ₂ := by dsimp only [μ₂]; infer_instance
        let Δ : ℝ → ℝ := fun s ↦
          (μ₂.real {z | ∑ i, ![b + ε, b - ε] i * z i ≤ α - s} -
            μ₂.real {z | ∑ i, ![b, b] i * z i ≤ α - s}) * weightedExpPDF ws_rest s
        have h_int_eq :
            (∫ s in (0 : ℝ)..α,
              μ₂.real {z | ∑ i, ![b + ε, b - ε] i * z i ≤ α - s} * weightedExpPDF ws_rest s) -
            (∫ s in (0 : ℝ)..α,
              μ₂.real {z | ∑ i, ![b, b] i * z i ≤ α - s} * weightedExpPDF ws_rest s) =
            ∫ s in (0 : ℝ)..α, Δ s := by
          obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := α)).exists_bound_of_continuousOn
            (continuous_weightedExpPDF ws_rest).continuousOn
          have hint_pair : ∀ u₁ u₂ : ℝ, IntervalIntegrable
              (fun s ↦ μ₂.real {z | ∑ i, ![u₁, u₂] i * z i ≤ α - s} *
                weightedExpPDF ws_rest s) volume 0 α := fun u₁ u₂ ↦ by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα_pos.le]
            have hanti : Antitone (fun s : ℝ ↦
                μ₂.real {z : Fin 2 → ℝ | ∑ i, ![u₁, u₂] i * z i ≤ α - s}) :=
              fun s₁ s₂ hs ↦ measureReal_mono fun z hz ↦ by dsimp at hz ⊢; linarith
            have hmeas : Measurable (fun s : ℝ ↦
                μ₂.real {z | ∑ i, ![u₁, u₂] i * z i ≤ α - s} * weightedExpPDF ws_rest s) :=
              hanti.measurable.mul (continuous_weightedExpPDF ws_rest).measurable
            refine (integrableOn_const (C := max M 0) (hs := measure_Ioc_lt_top.ne)).mono'
              hmeas.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hg_nn : 0 ≤ weightedExpPDF ws_rest s := weightedExpPDF_nonneg hws_rest hs.1.le
            have hgs_M : weightedExpPDF ws_rest s ≤ max M 0 := by
              have h1 := hM s (Ioc_subset_Icc_self hs)
              rw [Real.norm_of_nonneg hg_nn] at h1
              exact h1.trans (le_max_left M 0)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg hg_nn]
            exact (mul_le_mul measureReal_le_one hgs_M hg_nn zero_le_one).trans_eq (one_mul _)
          rw [← intervalIntegral.integral_sub (hint_pair _ _) (hint_pair _ _)]
          exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [Δ]; ring
        have hpos_int : 0 < ∫ s in (0 : ℝ)..α, Δ s := by
          obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := α)).exists_bound_of_continuousOn
            (continuous_weightedExpPDF ws_rest).continuousOn
          have hint_Δ : IntegrableOn Δ (Ioc 0 α) volume := by
            have hanti₁ : Antitone (fun s : ℝ ↦
                μ₂.real {z : Fin 2 → ℝ | ∑ i, ![b + ε, b - ε] i * z i ≤ α - s}) :=
              fun s₁ s₂ hs ↦ measureReal_mono fun z hz ↦ by dsimp at hz ⊢; linarith
            have hanti₂ : Antitone (fun s : ℝ ↦
                μ₂.real {z : Fin 2 → ℝ | ∑ i, ![b, b] i * z i ≤ α - s}) :=
              fun s₁ s₂ hs ↦ measureReal_mono fun z hz ↦ by dsimp at hz ⊢; linarith
            have hmeas : Measurable Δ :=
              (hanti₁.measurable.sub hanti₂.measurable).mul
                (continuous_weightedExpPDF ws_rest).measurable
            refine (integrableOn_const (C := 2 * max M 0) (hs := measure_Ioc_lt_top.ne)).mono'
              hmeas.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hg_nn : 0 ≤ weightedExpPDF ws_rest s := weightedExpPDF_nonneg hws_rest hs.1.le
            have hgs_M : weightedExpPDF ws_rest s ≤ max M 0 := by
              have h1 := hM s (Ioc_subset_Icc_self hs)
              rw [Real.norm_of_nonneg hg_nn] at h1
              exact h1.trans (le_max_left M 0)
            have hle1 := measureReal_le_one (μ := μ₂)
              (s := {z | ∑ i, ![b + ε, b - ε] i * z i ≤ α - s})
            have hle2 := measureReal_le_one (μ := μ₂)
              (s := {z | ∑ i, ![b, b] i * z i ≤ α - s})
            have hd_bd : |μ₂.real {z | ∑ i, ![b + ε, b - ε] i * z i ≤ α - s} -
                μ₂.real {z | ∑ i, ![b, b] i * z i ≤ α - s}| ≤ 2 :=
              (abs_sub _ _).trans (by
                rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
                linarith)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
            exact mul_le_mul hd_bd hgs_M hg_nn zero_le_two
          rw [intervalIntegral.integral_of_le hα_pos.le]
          refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_Δ).mpr ?_
          · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
            have hg_nn : 0 ≤ weightedExpPDF ws_rest s := weightedExpPDF_nonneg hws_rest hs.1.le
            have hdiff_nn : 0 ≤ μ₂.real {z | ∑ i, ![b + ε, b - ε] i * z i ≤ α - s} -
                μ₂.real {z | ∑ i, ![b, b] i * z i ≤ α - s} := by
              rcases eq_or_lt_of_le hs.2 with rfl | hsα
              · have hs0₁ : μ₂.real {z | ∑ i, ![b + ε, b - ε] i * z i ≤ 0} = 0 := by
                  rw [hswap_t 0,
                    measureReal_two_exp_eq_of_lt (by linarith) (by linarith) le_rfl]
                  simp only [neg_zero, zero_div, exp_zero, mul_one, add_sub_sub_cancel]
                  rw [div_self (by positivity), sub_self]
                have hs0₂ : μ₂.real {z | ∑ i, ![b, b] i * z i ≤ 0} = 0 := by
                  rw [measureReal_two_exp_eq_self hb_pos le_rfl]; simp
                rw [sub_self, hs0₁, hs0₂, sub_self]
              · exact sub_nonneg.mpr (h_two_gt (sub_pos.mpr hsα) (by linarith [hs.1])).le
            exact mul_nonneg hdiff_nn hg_nn
          · have hsub : Ioo (0 : ℝ) α ⊆ Function.support Δ ∩ Ioc 0 α := fun s hs ↦ by
              refine ⟨Function.mem_support.mpr ?_, Ioo_subset_Ioc_self hs⟩
              have hdiff_pos : 0 < μ₂.real {z | ∑ i, ![b + ε, b - ε] i * z i ≤ α - s} -
                  μ₂.real {z | ∑ i, ![b, b] i * z i ≤ α - s} :=
                sub_pos.mpr (h_two_gt (sub_pos.mpr hs.2) (by linarith [hs.1]))
              have hg_pos : 0 < weightedExpPDF ws_rest s :=
                weightedExpPDF_pos hne_rest hws_rest hs.1
              exact (mul_pos hdiff_pos hg_pos).ne'
            exact lt_of_lt_of_le (by simp [hα_pos]) (measure_mono hsub)
        linarith [h_int_eq, hpos_int]
    exact absurd (hw_max hu_mem) (not_le_of_gt h_cdf_gt)
  let a : ℝ := w j₀
  have ha_pos : 0 < a := hw_pos j₀
  have ha_lt_b : a < b := h_strict_lt j₀ hj₀_ne
  have h_all_eq : ∀ j : Fin n, w j = if j = iMax then b else a := by
    intro j
    by_cases hj : j = iMax
    · simp [hj, b]
    · simp only [hj, ↓reduceIte]
      rcases le_or_gt n 2 with hn2 | hn3
      · have hj_eq : j = j₀ := by
          have : n = 2 := by omega
          subst this
          fin_cases iMax <;> fin_cases j <;> fin_cases j₀ <;> simp_all
        simp [a, hj_eq]
      · by_contra hne
        have hlen : 2 ≤ (List.ofFn w).length := by simp; omega
        have hws_pos : ∀ v ∈ List.ofFn w, 0 < v := fun v hv ↦ by
          rcases List.mem_ofFn.mp hv with ⟨k, rfl⟩; exact hw_pos k
        have heq_j₀ : expKernelPhi (List.ofFn w) α a = expKernelPhi (List.ofFn w) α b :=
          expKernelPhi_eq_of_isMaxOn hn3 hα_pos hw_mem hw_max hw_pos hj₀_ne
        have heq_j : expKernelPhi (List.ofFn w) α (w j) = expKernelPhi (List.ofFn w) α b :=
          expKernelPhi_eq_of_isMaxOn hn3 hα_pos hw_mem hw_max hw_pos hj
        have hwj_lt_b : w j < b := h_strict_lt j hj
        rcases lt_or_gt_of_ne hne with hwj_lt_a | ha_lt_wj
        · exact expKernelPhi_at_most_two_roots hlen hws_pos hα_pos (hw_pos j) hwj_lt_a
            ha_lt_b heq_j heq_j₀ rfl
        · exact expKernelPhi_at_most_two_roots hlen hws_pos hα_pos ha_pos ha_lt_wj
            hwj_lt_b heq_j₀ heq_j rfl
  have hsum_eq : b + ((n - 1 : ℕ) : ℝ) * a = 1 := by
    have hsum := hw_mem.2
    simp_rw [h_all_eq] at hsum
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ if j = iMax then b else a)
      (Finset.mem_univ iMax)] at hsum
    have h_er : ∑ j ∈ Finset.univ.erase iMax, (if j = iMax then b else a) =
        ∑ _ ∈ Finset.univ.erase iMax, a :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [ite_eq_left rfl, h_er, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ iMax), Finset.card_fin] at hsum
    exact hsum
  exact ⟨iMax, a, b, ha_pos, ha_lt_b, hb_lt1, hsum_eq, hb_gt, h_all_eq⟩

end ProbabilityTheory

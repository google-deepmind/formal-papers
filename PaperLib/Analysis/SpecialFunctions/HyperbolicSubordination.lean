module

public import PaperLib.Analysis.PDE.TorusHeatMonotonicity
public import PaperLib.Analysis.SpecialFunctions.HyperbolicRatioKernels

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Bochner Subordination, Sharp Positivity Threshold, and Telescoping Hyperbolic Kernels

Develops the positivity, sharp $\alpha = 1 / 2$ sign-change threshold, and causal telescoping
convolution calculus for fractional hyperbolic inverse Laplace kernels:

1. **Heat-kernel derivative formula and positivity at $\alpha = 1 / 2$**: identifies
   `Real.sinhRatioKernel (1 / 2) l₁ l₂ t` with a negative spatial derivative of the $2\pi$-periodic
   heat kernel `UnitAddTorus.periodicHeatKernel2Pi`, deducing nonnegativity from strict spatial
   antitonicity on $[0, \pi]$.
2. **Bochner subordination and positivity on $(0, 1 / 2]$**: expresses `Real.sinhRatioKernel α` for
   $0 < \alpha < 1 / 2$ as the subordination integral of `Real.sinhRatioKernel (1 / 2)` against the
   one-sided $(2\alpha)$-stable subordinator density `ProbabilityTheory.stableSubDensity (4 * α)`,
   and relates `Real.coshRatioKernel` to a sum of two `Real.sinhRatioKernel` terms.
3. **Sharp sign-change threshold for $1 / 2 < \alpha < 1$**: proves that both
   `Real.sinhRatioKernel` ($0 < l_1 < l_2$) and `Real.coshRatioKernel` ($0 \le l_1 < l_2$) take
   strictly negative values on $(0, \infty)$ whenever $1 / 2 < \alpha < 1$, characterizing global
   nonnegativity by $\alpha \le 1 / 2$.
4. **Telescoping difference-ratio kernel (`Real.sinhDiffCoshSinhKernel`)**: constructs the
   continuous $L^1(0, \infty)$ causal kernel inverting
   $s \mapsto \sinh((l_1 - l_2) s^\alpha) / (\cosh(l_1 s^\alpha) \sinh(l_2 s^\alpha))$ via iterated
   $(2 l_2)$-step causal convolutions, establishing definite sign and sharp $L^1(0, t]$ bounds
   for $0 < \alpha \le 1 / 2$.

## Main declarations

* `Real.sinhRatioKernel_half_eq_neg_deriv_periodicHeatKernel2Pi`, `Real.sinhRatioKernel_half_nonneg`
* `Real.sinhRatioKernel_subordination`, `Real.sinhRatioKernel_nonneg`,
  `Real.coshRatioKernel_eq_add_sinhRatioKernel`, `Real.coshRatioKernel_nonneg`
* `Real.exists_sinhRatioKernel_neg`, `Real.exists_coshRatioKernel_neg`,
  `Real.nonneg_sinhRatioKernel_iff`, `Real.nonneg_coshRatioKernel_iff`
* `Real.sinhDiffCoshSinhKernel`, `Real.sinhDiffCoshSinhKernel_of_nonpos`,
  `Real.continuous_sinhDiffCoshSinhKernel`, `Real.integrableOn_sinhDiffCoshSinhKernel_Ioi`,
  `Real.laplace_sinhDiffCoshSinhKernel`, `Real.integral_sinhDiffCoshSinhKernel_Ioi`,
  `Real.sinhDiffCoshSinhKernel_nonneg_of_le`, `Real.sinhDiffCoshSinhKernel_nonpos_of_le`,
  `Real.integral_abs_sinhDiffCoshSinhKernel_Ioc_le`

## References

* Soura Sana, Bankim C. Mandal, *Dirichlet-Neumann Waveform Relaxation Algorithm for Time
  Fractional Diffusion Equation in Heterogeneous Media*, arXiv:2301.12909 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal Real Topology

namespace Real

/-! ### Section 1: Periodic Heat Kernel Derivative Formula and Positivity at `α = 1 / 2` -/

private lemma tsum_int_eq_add_tsum_nat {g : ℤ → ℝ} (hg : Summable g) :
    (∑' k : ℤ, g k) = (∑' n : ℕ, g (Int.ofNat n)) + ∑' n : ℕ, g (Int.negSucc n) := by
  have hg₁ : Summable fun n : ℕ ↦ g (Int.ofNat n) :=
    hg.comp_injective fun _ _ h ↦ Int.ofNat.inj h
  have hg₂ : Summable fun n : ℕ ↦ g (Int.negSucc n) :=
    hg.comp_injective fun _ _ h ↦ Int.negSucc.inj h
  have hrec : (Int.rec (fun n ↦ g (Int.ofNat n)) (fun n ↦ g (Int.negSucc n)) : ℤ → ℝ) = g :=
    funext fun k ↦ by cases k <;> rfl
  exact hrec ▸ (hg₁.hasSum.int_rec hg₂.hasSum).tsum_eq

private lemma stableSubDensity_one_eq_gaussian {l t : ℝ} (hl : 0 < l) (ht : 0 < t) :
    stableSubDensity 1 l t =
      l * (1 / 2) * t ^ (-(3 / 2 : ℝ)) * (√π)⁻¹ * exp (-l ^ 2 / (4 * t)) := by
  have hmw := rpow_mul_mWright_eq_stableSubDensity (α := 1 / 2) (l := l) (t := t)
    (by norm_num) (by norm_num) hl ht
  rw [show (2 : ℝ) * (1 / 2) = 1 by ring, show -((1 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) by ring,
    mWright_half] at hmw
  rw [← hmw]
  have hsq : -((l * t ^ (-(1 / 2 : ℝ))) ^ 2) / 4 = -l ^ 2 / (4 * t) := by
    rw [mul_pow, ← rpow_natCast (t ^ _), Nat.cast_ofNat, ← rpow_mul ht.le,
      show -(1 / 2 : ℝ) * 2 = -1 by ring, rpow_neg_one]
    field_simp [ht.ne']
  rw [hsq]; ring

/-- At `α = 1 / 2`, `Real.sinhRatioKernel (1 / 2) l₁ l₂ t` is `-(2π² / l₂²)` times the spatial
derivative of `UnitAddTorus.periodicHeatKernel2Pi (π² t / l₂²)` at `π (l₂ - l₁) / l₂`. -/
theorem sinhRatioKernel_half_eq_neg_deriv_periodicHeatKernel2Pi {l₁ l₂ t : ℝ}
    (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂) (ht : 0 < t) :
    sinhRatioKernel (1 / 2) l₁ l₂ t =
      -(2 * π ^ 2 / l₂ ^ 2) *
        deriv (UnitAddTorus.periodicHeatKernel2Pi (π ^ 2 * t / l₂ ^ 2))
          (π * (l₂ - l₁) / l₂) := by
  have hl₂ : 0 < l₂ := hl₁.trans hl₁₂
  set τ : ℝ := π ^ 2 * t / l₂ ^ 2
  have hτ : 0 < τ := by positivity
  set z₀ : ℝ := π * (l₂ - l₁) / l₂
  set σ : ℝ := √(τ / (2 * π ^ 2))
  have hσ_pos : 0 < σ := sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = t / (2 * l₂ ^ 2) := by
    dsimp only [σ, τ]; rw [sq_sqrt (by positivity)]; field_simp [pi_ne_zero, hl₂.ne']
  have h2σ_sq : 2 * σ ^ 2 = τ / π ^ 2 := by
    dsimp only [σ]; rw [sq_sqrt (by positivity)]; field_simp [pi_ne_zero]
  have hper_eq : UnitAddTorus.periodicHeatKernel2Pi τ =
      fun z : ℝ ↦ (4 * π * τ) ^ (-(1 / 2 : ℝ)) * gaussianLatticeSum (-z / (2 * π)) σ := by
    ext z
    rw [UnitAddTorus.periodicHeatKernel2Pi_def, gaussianLatticeSum_def]
    congr 1; refine tsum_congr fun k ↦ ?_
    congr 1; rw [h2σ_sq]; field_simp [pi_ne_zero, hτ.ne']; ring
  set c₀ : ℝ := -z₀ / (2 * π)
  have hlin : HasDerivAt (fun z : ℝ ↦ -z / (2 * π)) (-1 / (2 * π)) z₀ := by
    simpa [neg_div] using ((hasDerivAt_id z₀).neg.div_const (2 * π))
  have hderiv : HasDerivAt (UnitAddTorus.periodicHeatKernel2Pi τ)
      ((4 * π * τ) ^ (-(1 / 2 : ℝ)) *
        ((∑' k : ℤ, ((k : ℝ) - c₀) / σ ^ 2 * exp (-((k : ℝ) - c₀) ^ 2 / (2 * σ ^ 2))) *
          (-1 / (2 * π)))) z₀ := by
    rw [hper_eq]
    exact ((hasDerivAt_gaussianLatticeSum c₀ σ).comp z₀ hlin).const_mul _
  have hsumm : Summable fun k : ℤ ↦
      ((k : ℝ) - c₀) / σ ^ 2 * exp (-((k : ℝ) - c₀) ^ 2 / (2 * σ ^ 2)) := by
    have h1 := (summable_pow_mul_exp_neg_sub_sq 1 c₀ hσ_pos.ne').mul_left (1 / σ ^ 2)
    have h0 := (summable_pow_mul_exp_neg_sub_sq 0 c₀ hσ_pos.ne').mul_left (c₀ / σ ^ 2)
    refine (h1.sub h0).congr fun k ↦ ?_
    simp only [pow_one, pow_zero, one_mul]; ring
  have hpre : -(2 * π ^ 2 / l₂ ^ 2) * ((4 * π * τ) ^ (-(1 / 2 : ℝ)) * (-1 / (2 * π))) =
      (1 / (2 * l₂)) * t ^ (-(1 / 2 : ℝ)) * (√π)⁻¹ := by
    have h4πτ : 4 * π * τ = (2 * π / l₂) ^ (2 : ℝ) * π * t := by
      dsimp only [τ]; rw [rpow_two]; field_simp [hl₂.ne']; ring
    rw [h4πτ, mul_rpow (by positivity) ht.le, mul_rpow (by positivity) pi_pos.le,
      ← rpow_mul (by positivity), show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, rpow_neg_one,
      rpow_neg pi_pos.le, ← sqrt_eq_rpow]
    field_simp [pi_ne_zero, hl₂.ne', (sqrt_pos.mpr pi_pos).ne']
  rw [hderiv.deriv]
  have hpull : -(2 * π ^ 2 / l₂ ^ 2) * ((4 * π * τ) ^ (-(1 / 2 : ℝ)) *
      ((∑' k : ℤ, ((k : ℝ) - c₀) / σ ^ 2 * exp (-((k : ℝ) - c₀) ^ 2 / (2 * σ ^ 2))) *
        (-1 / (2 * π)))) =
      ∑' k : ℤ, ((1 / (2 * l₂)) * t ^ (-(1 / 2 : ℝ)) * (√π)⁻¹) *
        (((k : ℝ) - c₀) / σ ^ 2 * exp (-((k : ℝ) - c₀) ^ 2 / (2 * σ ^ 2))) := by
    rw [tsum_mul_left, ← hpre]; ring
  rw [hpull, tsum_int_eq_add_tsum_nat (hsumm.mul_left _)]
  have hc₀_val : ∀ x : ℝ, x - c₀ = (l₂ - l₁ + 2 * l₂ * x) / (2 * l₂) := fun x ↦ by
    dsimp only [c₀, z₀]; field_simp [pi_ne_zero, hl₂.ne']; ring
  have ht_pow : t ^ (-(1 / 2 : ℝ)) / t = t ^ (-(3 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← rpow_neg_one t, ← rpow_add ht]; norm_num
  have hterm : ∀ x : ℝ, ((1 / (2 * l₂)) * t ^ (-(1 / 2 : ℝ)) * (√π)⁻¹) *
      ((x - c₀) / σ ^ 2 * exp (-(x - c₀) ^ 2 / (2 * σ ^ 2))) =
      (l₂ - l₁ + 2 * l₂ * x) * (1 / 2) * t ^ (-(3 / 2 : ℝ)) * (√π)⁻¹ *
        exp (-(l₂ - l₁ + 2 * l₂ * x) ^ 2 / (4 * t)) := fun x ↦ by
    have hexp : -(x - c₀) ^ 2 / (2 * σ ^ 2) = -(l₂ - l₁ + 2 * l₂ * x) ^ 2 / (4 * t) := by
      rw [hc₀_val x, show 2 * σ ^ 2 = t / l₂ ^ 2 by rw [hσ_sq]; ring]
      field_simp [hl₂.ne', ht.ne']; ring
    have hcoef : ((1 / (2 * l₂)) * t ^ (-(1 / 2 : ℝ)) * (√π)⁻¹) * ((x - c₀) / σ ^ 2) =
        (l₂ - l₁ + 2 * l₂ * x) * (1 / 2) * (t ^ (-(1 / 2 : ℝ)) / t) * (√π)⁻¹ := by
      rw [hc₀_val x, hσ_sq]; field_simp [hl₂.ne', ht.ne']
    rw [hexp, ← mul_assoc, hcoef, ht_pow]
  have hpos_sum : (∑' n : ℕ, ((1 / (2 * l₂)) * t ^ (-(1 / 2 : ℝ)) * (√π)⁻¹) *
      (((Int.ofNat n : ℝ) - c₀) / σ ^ 2 *
        exp (-((Int.ofNat n : ℝ) - c₀) ^ 2 / (2 * σ ^ 2)))) =
      stretchedExpGeomKernel (1 / 2) (l₂ - l₁) (2 * l₂) 1 t := by
    rw [stretchedExpGeomKernel_def, show (2 : ℝ) * (1 / 2) = 1 by ring]
    refine tsum_congr fun n ↦ ?_
    have hln : 0 < l₂ - l₁ + (n : ℝ) * (2 * l₂) :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hl₁₂) (by positivity)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, hterm (n : ℝ), one_pow, one_mul,
      stableSubDensity_one_eq_gaussian hln ht]
    congr 4 <;> ring
  have hneg_sum : (∑' n : ℕ, ((1 / (2 * l₂)) * t ^ (-(1 / 2 : ℝ)) * (√π)⁻¹) *
      (((Int.negSucc n : ℝ) - c₀) / σ ^ 2 *
        exp (-((Int.negSucc n : ℝ) - c₀) ^ 2 / (2 * σ ^ 2)))) =
      -stretchedExpGeomKernel (1 / 2) (l₂ + l₁) (2 * l₂) 1 t := by
    rw [stretchedExpGeomKernel_def, show (2 : ℝ) * (1 / 2) = 1 by ring, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    have harg : l₂ - l₁ + 2 * l₂ * (Int.negSucc n : ℝ) = -(l₂ + l₁ + (n : ℝ) * (2 * l₂)) := by
      rw [Int.cast_negSucc]; push_cast; ring
    rw [hterm (Int.negSucc n : ℝ), harg, neg_sq, one_pow, one_mul,
      stableSubDensity_one_eq_gaussian (by positivity : 0 < l₂ + l₁ + (n : ℝ) * (2 * l₂)) ht]
    ring
  rw [hpos_sum, hneg_sum, sinhRatioKernel_def, sub_eq_add_neg]

/-- Nonnegativity of `Real.sinhRatioKernel (1 / 2) l₁ l₂ t` for `0 ≤ l₁ < l₂` and all `t : ℝ`. -/
theorem sinhRatioKernel_half_nonneg {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (t : ℝ) :
    0 ≤ sinhRatioKernel (1 / 2) l₁ l₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [sinhRatioKernel_of_nonpos (by norm_num) (by norm_num) ht]
  · rcases hl₁.eq_or_lt with rfl | hl₁_pos
    · rw [sinhRatioKernel_zero_left]
    · have hl₂ : 0 < l₂ := hl₁_pos.trans hl₁₂
      rw [sinhRatioKernel_half_eq_neg_deriv_periodicHeatKernel2Pi hl₁_pos hl₁₂ ht]
      have hz₀ : π * (l₂ - l₁) / l₂ ∈ Ioo 0 π :=
        ⟨by positivity, (div_lt_iff₀ hl₂).mpr (by nlinarith [pi_pos])⟩
      have hτ : 0 < π ^ 2 * t / l₂ ^ 2 := by positivity
      have hd_le : deriv (UnitAddTorus.periodicHeatKernel2Pi (π ^ 2 * t / l₂ ^ 2))
          (π * (l₂ - l₁) / l₂) ≤ 0 := by
        rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds hz₀.1 hz₀.2)]
        exact (UnitAddTorus.strictAntiOn_periodicHeatKernel2Pi_Ioo hτ).antitoneOn.derivWithin_nonpos
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hd_le

/-! ### Section 2: Bochner Subordination and Positivity for `0 < α ≤ 1 / 2` -/

private lemma exists_stableSubDensity_le_div_t {α : ℝ} (hα₀ : 0 < α) (hα : α < 1 / 2) :
    ∃ M ≥ (0 : ℝ), ∀ u > 0, ∀ t > 0, stableSubDensity (4 * α) u t ≤ M / t := by
  have h2α₀ : 0 < 2 * α := by linarith
  have h2α₁ : 2 * α < 1 := by linarith
  have h4α₀ : 0 < 4 * α := by linarith
  have h4α₂ : 4 * α < 2 := by linarith
  let φ : ℝ → ℝ := fun x ↦ x * (2 * α) * mWright (2 * α) x
  have hφ_cont : Continuous φ :=
    (continuous_id.mul continuous_const).mul (continuous_mWright h2α₀ h2α₁)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hφ_cont.continuousOn
  let s₁ : ℝ := (stableSubScale (4 * α) 1 : ℝ)
  have hs₁_pos : 0 < s₁ := NNReal.coe_pos.mpr (stableSubScale_pos h4α₀ h4α₂ one_pos)
  let B₂ : ℝ := Gamma (4 * α / 2)⁻¹ / (π * (4 * α / 2) * s₁)
  let M : ℝ := max (max B₁ B₂) 0
  refine ⟨M, le_max_right _ _, fun u hu t ht ↦ ?_⟩
  let x : ℝ := u * t ^ (-(2 * α))
  have hx : 0 < x := mul_pos hu (rpow_pos_of_pos ht _)
  have hφ_le : φ x ≤ M := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have hb := hB₁ x ⟨hx.le, hx1⟩
      rw [Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans (hb.trans ((le_max_left B₁ B₂).trans (le_max_left _ 0)))
    · have hφ_eq : φ x = stableSubDensity (4 * α) x 1 := by
        have h := rpow_mul_mWright_eq_stableSubDensity h2α₀ h2α₁ hx one_pos
        simpa [φ, show 2 * (2 * α) = 4 * α by ring] using h
      have hscale_le : s₁ ≤ (stableSubScale (4 * α) x : ℝ) := by
        have hcos : 0 < cos (π * (4 * α / 2) / 2) := by
          rw [show π * (4 * α / 2) / 2 = π * α by ring]
          exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
        dsimp only [s₁]
        rw [stableSubScale_of_pos h4α₀ h4α₂ one_pos, stableSubScale_of_pos h4α₀ h4α₂ hx]
        exact rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      have hsd := stableSubDensity_le h4α₀ h4α₂ hx 1
      have hG_pos : 0 < Gamma (4 * α / 2)⁻¹ := Gamma_pos_of_pos (inv_pos.mpr (by linarith))
      have hπ_pos : 0 < π * (4 * α / 2) := mul_pos pi_pos (by linarith)
      have hB₂ : stableSubDensity (4 * α) x 1 ≤ B₂ :=
        hsd.trans (div_le_div_of_nonneg_left hG_pos.le (mul_pos hπ_pos hs₁_pos)
          (mul_le_mul_of_nonneg_left hscale_le hπ_pos.le))
      exact (hφ_eq ▸ hB₂).trans ((le_max_right B₁ B₂).trans (le_max_left _ 0))
  have hident : stableSubDensity (4 * α) u t = φ x / t := by
    have h := (rpow_mul_mWright_eq_stableSubDensity h2α₀ h2α₁ hu ht).symm
    rw [show 2 * (2 * α) = 4 * α by ring, show -(2 * α + 1) = -1 + -(2 * α) by ring,
      rpow_add ht, rpow_neg_one] at h
    rw [h]; dsimp only [φ, x]; field_simp [ht.ne']
  rw [hident]
  exact div_le_div_of_nonneg_right hφ_le ht.le

/-- **Bochner subordination for `Real.sinhRatioKernel`**: for `0 < α < 1 / 2`, `0 ≤ l₁ < l₂`, and
`0 < t`, `sinhRatioKernel α l₁ l₂ t` is the subordination integral of
`sinhRatioKernel (1 / 2) l₁ l₂` against `ProbabilityTheory.stableSubDensity (4 * α)`. -/
theorem sinhRatioKernel_subordination {α l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα : α < 1 / 2)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (ht : 0 < t) :
    sinhRatioKernel α l₁ l₂ t =
      ∫ u in Ioi (0 : ℝ), sinhRatioKernel (1 / 2) l₁ l₂ u *
        ProbabilityTheory.stableSubDensity (4 * α) u t := by
  have hα₁ : α < 1 := by linarith
  have h4α₀ : 0 < 4 * α := by linarith
  have h4α₂ : 4 * α < 2 := by linarith
  set K₁ : ℝ → ℝ := sinhRatioKernel (1 / 2) l₁ l₂
  have hK₁_cont : Continuous K₁ :=
    continuous_sinhRatioKernel (by norm_num) (by norm_num) hl₁ hl₁₂
  have hK₁_int : IntegrableOn K₁ (Ioi 0) volume :=
    integrableOn_sinhRatioKernel_Ioi (by norm_num) (by norm_num) hl₁ hl₁₂
  have hK₁_nn : ∀ u, 0 ≤ K₁ u := sinhRatioKernel_half_nonneg hl₁ hl₁₂
  let g : ℝ → ℝ := fun τ ↦ ∫ u in Ioi (0 : ℝ), K₁ u * stableSubDensity (4 * α) u τ
  obtain ⟨M, hM₀, hM_bd⟩ := exists_stableSubDensity_le_div_t hα₀ hα
  have hg_cont : ContinuousOn g (Ioi 0) := by
    rw [isOpen_Ioi.continuousOn_iff]
    intro t₀ ht₀
    rw [mem_Ioi] at ht₀
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (2 * M / t₀) * |K₁ u|)
      (Eventually.of_forall fun τ ↦
        (hK₁_cont.measurable.mul ((measurable_uncurry_stableSubDensity h4α₀ h4α₂).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      (Eventually.mono (Ioo_mem_nhds (half_lt_self ht₀) (lt_two_mul_self ht₀)) fun τ hτ ↦
        ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      (hK₁_int.norm.const_mul (2 * M / t₀))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
        (continuous_const.mul (continuous_stableSubDensity (4 * α) u)).continuousAt)
    have hsd_nn := stableSubDensity_nonneg (4 * α) u τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsd_nn, mul_comm |K₁ u|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc stableSubDensity (4 * α) u τ ≤ M / τ := hM_bd u hu τ (lt_trans (half_pos ht₀) hτ.1)
      _ ≤ M / (t₀ / 2) := div_le_div_of_nonneg_left hM₀ (half_pos ht₀) hτ.1.le
      _ = 2 * M / t₀ := by ring
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let H : ℝ → ℝ → ℝ → ℝ := fun s u τ ↦ exp (-(s * τ)) * (K₁ u * stableSubDensity (4 * α) u τ)
  have hprod_int : ∀ s : ℝ, 0 < s → Integrable (Function.uncurry (H s)) (μ.prod μ) := fun s hs ↦ by
    have hmeas : Measurable (Function.uncurry (H s)) :=
      (continuous_exp.comp (continuous_const.mul continuous_snd).neg).measurable.mul
        ((hK₁_cont.comp continuous_fst).measurable.mul
          (measurable_uncurry_stableSubDensity h4α₀ h4α₂))
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    have hslice_int : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn (H s u) (Ioi 0) volume := fun u _ ↦ by
      refine ((integrableOn_stableSubDensity (4 * α) u).const_mul (K₁ u)).mono'
        (Continuous.aestronglyMeasurable
          (have := continuous_stableSubDensity (4 * α) u; by dsimp only [H]; fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
      have hnn := mul_nonneg (hK₁_nn u) (stableSubDensity_nonneg (4 * α) u τ)
      dsimp only [H]
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos (-(s * τ))).le hnn)]
      exact mul_le_of_le_one_left hnn
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (mem_Ioi.mp hτ).le)))
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi hslice_int, ?_⟩
    have hrow_eq : ∀ u ∈ Ioi (0 : ℝ),
        (∫ τ, ‖H s u τ‖ ∂μ) = exp (-(s ^ (2 * α) * u)) * K₁ u := fun u hu ↦ by
      have hcongr : (∫ τ in Ioi (0 : ℝ), ‖H s u τ‖) =
          K₁ u * ∫ τ in Ioi (0 : ℝ), exp (-(s * τ)) * stableSubDensity (4 * α) u τ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have hnn := mul_nonneg (exp_pos (-(s * τ))).le
          (mul_nonneg (hK₁_nn u) (stableSubDensity_nonneg (4 * α) u τ))
        dsimp only [H]; rw [Real.norm_of_nonneg hnn]; ring
      rw [hcongr, laplace_stableSubDensity h4α₀ h4α₂ hu hs.le,
        show 4 * α / 2 = 2 * α by ring, mul_comm u (s ^ (2 * α)), mul_comm (K₁ u)]
    have hbase : IntegrableOn (fun u : ℝ ↦ exp (-(s ^ (2 * α) * u)) * K₁ u) (Ioi 0) volume := by
      refine hK₁_int.norm.mono'
        ((continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul
          hK₁_int.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hK₁_nn u)),
        Real.norm_of_nonneg (hK₁_nn u)]
      exact mul_le_of_le_one_left (hK₁_nn u)
        (exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (rpow_pos_of_pos hs (2 * α)).le (mem_Ioi.mp hu).le)))
    exact hbase.congr_fun (fun u hu ↦ (hrow_eq u hu).symm) measurableSet_Ioi
  have hg_int : IntegrableOn (fun τ : ℝ ↦ exp (-(1 * τ)) * g τ) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun τ : ℝ ↦ ∫ u, H 1 u τ ∂μ) (Ioi 0) volume :=
      (hprod_int 1 one_pos).integral_prod_right
    exact h1.congr_fun (fun τ _ ↦ by dsimp only [g, μ, H]; rw [← integral_const_mul])
      measurableSet_Ioi
  have hf_int : IntegrableOn (fun τ : ℝ ↦ exp (-(1 * τ)) * sinhRatioKernel α l₁ l₂ τ)
      (Ioi 0) volume := by
    have _ := continuous_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂
    refine (integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂).norm.mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg zero_le_one (mem_Ioi.mp hτ).le)))
  refine eq_of_laplace_eq_of_continuousOn
    (continuous_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂).continuousOn hg_cont hf_int hg_int
    (fun s hs ↦ ?_) ht
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hswap := integral_integral_swap (hprod_int s hs0)
  have hrhs : (∫ τ in Ioi (0 : ℝ), exp (-(s * τ)) * g τ) =
      ∫ u in Ioi (0 : ℝ), exp (-(s ^ (2 * α) * u)) * K₁ u := by
    have h1 : (∫ τ in Ioi (0 : ℝ), exp (-(s * τ)) * g τ) = ∫ τ, (∫ u, H s u τ ∂μ) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
        dsimp only [g, μ, H]; rw [← integral_const_mul]
    rw [h1, ← hswap]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hpull : (∫ τ in Ioi (0 : ℝ), H s u τ) =
        K₁ u * ∫ τ in Ioi (0 : ℝ), exp (-(s * τ)) * stableSubDensity (4 * α) u τ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [H]; ring
    rw [hpull, laplace_stableSubDensity h4α₀ h4α₂ hu hs0.le,
      show 4 * α / 2 = 2 * α by ring, mul_comm u (s ^ (2 * α)), mul_comm (K₁ u)]
  rw [hrhs, laplace_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂ hs0,
    laplace_sinhRatioKernel (by norm_num) (by norm_num) hl₁ hl₁₂ (rpow_pos_of_pos hs0 (2 * α)),
    ← rpow_mul hs0.le, show 2 * α * (1 / 2 : ℝ) = α by ring]

/-- Nonnegativity of `Real.sinhRatioKernel α l₁ l₂ t` for `0 < α ≤ 1 / 2` and `0 ≤ l₁ < l₂`. -/
theorem sinhRatioKernel_nonneg {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (t : ℝ) :
    0 ≤ sinhRatioKernel α l₁ l₂ t := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · exact sinhRatioKernel_half_nonneg hl₁ hl₁₂ t
  · rcases le_or_gt t 0 with ht | ht
    · rw [sinhRatioKernel_of_nonpos hα₀ (by linarith) ht]
    · rw [sinhRatioKernel_subordination hα₀ hα_lt hl₁ hl₁₂ ht]
      exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦
        mul_nonneg (sinhRatioKernel_half_nonneg hl₁ hl₁₂ u) (stableSubDensity_nonneg _ _ _)

/-- Double-length decomposition expressing `Real.coshRatioKernel α l₁ l₂` as the sum of
`Real.sinhRatioKernel α (l₂ + l₁) (2 * l₂)` and `Real.sinhRatioKernel α (l₂ - l₁) (2 * l₂)`. -/
theorem coshRatioKernel_eq_add_sinhRatioKernel {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (t : ℝ) :
    coshRatioKernel α l₁ l₂ t =
      sinhRatioKernel α (l₂ + l₁) (2 * l₂) t + sinhRatioKernel α (l₂ - l₁) (2 * l₂) t := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  rcases le_or_gt t 0 with ht | ht
  · rw [coshRatioKernel_of_nonpos hα₀ hα₁ ht, sinhRatioKernel_of_nonpos hα₀ hα₁ ht,
      sinhRatioKernel_of_nonpos hα₀ hα₁ ht, add_zero]
  · have exp_int : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f (Ioi 0) volume →
        IntegrableOn (fun τ : ℝ ↦ exp (-(1 * τ)) * f τ) (Ioi 0) volume := fun hf_c hf_i ↦
      hf_i.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg zero_le_one (mem_Ioi.mp hτ).le))))
    have hc_cont := continuous_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂
    have hs1_cont := continuous_sinhRatioKernel hα₀ hα₁ (l₁ := l₂ + l₁) (l₂ := 2 * l₂)
      (by linarith) (by linarith)
    have hs2_cont := continuous_sinhRatioKernel hα₀ hα₁ (l₁ := l₂ - l₁) (l₂ := 2 * l₂)
      (by linarith) (by linarith)
    have hc_int := exp_int hc_cont (integrableOn_coshRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂)
    have hs1_int := exp_int hs1_cont
      (integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ (l₁ := l₂ + l₁) (l₂ := 2 * l₂)
        (by linarith) (by linarith))
    have hs2_int := exp_int hs2_cont
      (integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ (l₁ := l₂ - l₁) (l₂ := 2 * l₂)
        (by linarith) (by linarith))
    let g : ℝ → ℝ := fun τ ↦
      sinhRatioKernel α (l₂ + l₁) (2 * l₂) τ + sinhRatioKernel α (l₂ - l₁) (2 * l₂) τ
    have hg_int : IntegrableOn (fun τ : ℝ ↦ exp (-(1 * τ)) * g τ) (Ioi 0) volume :=
      (hs1_int.add hs2_int).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply, g]; ring)
        measurableSet_Ioi
    refine eq_of_laplace_eq_of_continuousOn (g := g) hc_cont.continuousOn
      (hs1_cont.add hs2_cont).continuousOn hc_int hg_int (fun s hs ↦ ?_) ht
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
    have hi1 := integrableOn_exp_neg_mul_of_le hs1_int hs
    have hi2 := integrableOn_exp_neg_mul_of_le hs2_int hs
    have hsplit : (∫ τ in Ioi (0 : ℝ), exp (-(s * τ)) * g τ) =
        (∫ τ in Ioi (0 : ℝ), exp (-(s * τ)) * sinhRatioKernel α (l₂ + l₁) (2 * l₂) τ) +
          ∫ τ in Ioi (0 : ℝ), exp (-(s * τ)) * sinhRatioKernel α (l₂ - l₁) (2 * l₂) τ := by
      rw [← integral_add hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [g]; ring
    rw [hsplit, laplace_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂ hs0.le,
      laplace_sinhRatioKernel hα₀ hα₁ (by linarith) (by linarith) hs0,
      laplace_sinhRatioKernel hα₀ hα₁ (by linarith) (by linarith) hs0]
    set w : ℝ := s ^ α
    have hw : 0 < w := rpow_pos_of_pos hs0 α
    have hsinh_ne : sinh (l₂ * w) ≠ 0 := (sinh_pos_iff.mpr (mul_pos hl₂ hw)).ne'
    have hcosh_ne : cosh (l₂ * w) ≠ 0 := (cosh_pos (l₂ * w)).ne'
    rw [show (l₂ + l₁) * w = l₂ * w + l₁ * w by ring,
      show (l₂ - l₁) * w = l₂ * w - l₁ * w by ring,
      show 2 * l₂ * w = 2 * (l₂ * w) by ring,
      sinh_add, sinh_sub, sinh_two_mul]
    field_simp [hsinh_ne, hcosh_ne]
    ring

/-- Nonnegativity of `Real.coshRatioKernel α l₁ l₂ t` for `0 < α ≤ 1 / 2` and `0 ≤ l₁ < l₂`. -/
theorem coshRatioKernel_nonneg {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (t : ℝ) :
    0 ≤ coshRatioKernel α l₁ l₂ t := by
  rw [coshRatioKernel_eq_add_sinhRatioKernel hα₀ (by linarith) hl₁ hl₁₂ t]
  exact add_nonneg (sinhRatioKernel_nonneg hα₀ hα (by linarith) (by linarith) t)
    (sinhRatioKernel_nonneg hα₀ hα (by linarith) (by linarith) t)

/-! ### Section 3: Sharp Sign-Change Theorems for `1 / 2 < α < 1` -/

private lemma cosh_sub_one_and_sinh_sub_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x ≤ sinh x ∧ cosh x - 1 ≤ 2 * x ^ 2 ∧ sinh x - x ≤ x ^ 3 := by
  have hx_self : x ≤ sinh x := by
    have hm : MonotoneOn (fun y : ℝ ↦ sinh y - y) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y _ ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ sinh w - w) (cosh y - 1) y :=
          (hasDerivAt_sinh y).sub (hasDerivAt_id y)
        rw [hd.deriv]; linarith [one_le_cosh y]
    have h := hm (le_rfl : (0 : ℝ) ∈ Ici 0) hx₀ hx₀
    dsimp only at h; rw [sinh_zero, sub_zero] at h; linarith
  have hexp1 : exp 1 ≤ 4 := by
    have hhalf : exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := add_one_le_exp (-1 / 2 : ℝ)
      have hprod : exp (-1 / 2 : ℝ) * exp (1 / 2 : ℝ) = 1 := by
        rw [← exp_add]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    have hsq : exp 1 = exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) := by
      rw [← exp_add]; norm_num
    rw [hsq]; nlinarith [exp_pos (1 / 2 : ℝ)]
  have hcosh_three : ∀ y ∈ Icc (0 : ℝ) 1, cosh y ≤ 3 := fun y hy ↦ by
    rw [cosh_eq]
    have h1 : exp y ≤ 4 := (exp_le_exp.mpr hy.2).trans hexp1
    have h2 : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith [hy.1])
    linarith
  have hsinh_three : ∀ y ∈ Icc (0 : ℝ) 1, sinh y ≤ 3 * y := fun y hy ↦ by
    have ha : AntitoneOn (fun z : ℝ ↦ sinh z - 3 * z) (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun z hz ↦ by
        rw [interior_Icc] at hz
        have h3z : HasDerivAt (fun w : ℝ ↦ 3 * w) 3 z := by
          simpa using (hasDerivAt_id z).const_mul 3
        have hd : HasDerivAt (fun w : ℝ ↦ sinh w - 3 * w) (cosh z - 3) z :=
          (hasDerivAt_sinh z).sub h3z
        rw [hd.deriv]; linarith [hcosh_three z ⟨hz.1.le, hz.2.le⟩]
    have h := ha ⟨le_rfl, zero_le_one⟩ hy hy.1
    dsimp only at h; rw [sinh_zero, mul_zero, sub_zero] at h; linarith
  have hcosh_sq : ∀ y ∈ Icc (0 : ℝ) 1, cosh y - 1 ≤ 2 * y ^ 2 := fun y hy ↦ by
    have ha : AntitoneOn (fun z : ℝ ↦ cosh z - 1 - 2 * z ^ 2) (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun z hz ↦ by
        rw [interior_Icc] at hz
        have h2z : HasDerivAt (fun w : ℝ ↦ 2 * w ^ 2) (4 * z) z := by
          have h0 := (hasDerivAt_pow 2 z).const_mul (2 : ℝ)
          exact h0.congr_deriv (by norm_num; ring)
        have hd : HasDerivAt (fun w : ℝ ↦ cosh w - 1 - 2 * w ^ 2) (sinh z - 4 * z) z :=
          (((hasDerivAt_cosh z).sub (hasDerivAt_const z 1)).sub h2z).congr_deriv (by ring)
        rw [hd.deriv]; linarith [hsinh_three z ⟨hz.1.le, hz.2.le⟩, hz.1]
    have h := ha ⟨le_rfl, zero_le_one⟩ hy hy.1
    dsimp only at h; rw [cosh_zero] at h; norm_num at h; linarith
  have hsinh_cube : sinh x - x ≤ x ^ 3 := by
    have ha : AntitoneOn (fun z : ℝ ↦ sinh z - z - z ^ 3) (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun z hz ↦ by
        rw [interior_Icc] at hz
        have h3z : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * z ^ 2) z :=
          (hasDerivAt_pow 3 z).congr_deriv (by norm_num)
        have hd : HasDerivAt (fun w : ℝ ↦ sinh w - w - w ^ 3) (cosh z - 1 - 3 * z ^ 2) z :=
          ((hasDerivAt_sinh z).sub (hasDerivAt_id z)).sub h3z
        rw [hd.deriv]; nlinarith [hcosh_sq z ⟨hz.1.le, hz.2.le⟩, sq_nonneg z]
    have h := ha ⟨le_rfl, zero_le_one⟩ ⟨hx₀, hx₁⟩ hx₀
    dsimp only at h; rw [sinh_zero] at h; norm_num at h; linarith
  exact ⟨hx_self, hcosh_sq x ⟨hx₀, hx₁⟩, hsinh_cube⟩

private lemma exists_neg_of_laplace_flat_at_zero {K : ℝ → ℝ} {α C δ : ℝ}
    (hK_cont : Continuous K) (hK_int : IntegrableOn K (Ioi 0) volume)
    (hc₀ : 0 < ∫ t in Ioi (0 : ℝ), K t) (hα : 1 / 2 < α) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hflat : ∀ s ∈ Ioo (0 : ℝ) δ,
      (∫ t in Ioi (0 : ℝ), K t) - (∫ t in Ioi (0 : ℝ), exp (-(s * t)) * K t) ≤
        C * s ^ (2 * α)) :
    ∃ t > 0, K t < 0 := by
  by_contra! h_nn
  have hex_pos : ∃ t₀ > 0, 0 < K t₀ := by
    by_contra! h_le
    have hzero : ∀ t ∈ Ioi (0 : ℝ), K t = 0 := fun t ht ↦ le_antisymm (h_le t ht) (h_nn t ht)
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero] at hc₀
    exact lt_irrefl 0 hc₀
  obtain ⟨t₀, ht₀, hKt₀⟩ := hex_pos
  let ε : ℝ := K t₀ / 2
  have hε : 0 < ε := half_pos hKt₀
  have hnhds : {t : ℝ | ε < K t} ∩ Ioi 0 ∈ 𝓝 t₀ :=
    Filter.inter_mem
      (hK_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hKt₀)))
      (Ioi_mem_nhds ht₀)
  obtain ⟨a₀, b₀, ht₀_ab, hab_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let a : ℝ := (a₀ + t₀) / 2
  let b : ℝ := (t₀ + b₀) / 2
  have ha_pos : 0 < a := (hab_sub ⟨by dsimp [a]; linarith [ht₀_ab.1, ht₀_ab.2],
    by dsimp [a]; linarith [ht₀_ab.1, ht₀_ab.2]⟩).2
  have hab : a < b := by dsimp [a, b]; linarith [ht₀_ab.1, ht₀_ab.2]
  have hK_ge : ∀ t ∈ Ioc a b, ε ≤ K t := fun t ht ↦
    (hab_sub ⟨by dsimp [a] at ht; linarith [ht₀_ab.1, ht.1],
      by dsimp [b] at ht; linarith [ht₀_ab.2, ht.2]⟩).1.le
  have h2α1 : 0 < 2 * α - 1 := by linarith
  let η : ℝ := (b - a) * a * ε / (4 * (C + 1))
  have hC1 : 0 < C + 1 := by linarith
  have hη : 0 < η := by positivity
  let s : ℝ := min (δ / 2) (min (1 / a) (η ^ (1 / (2 * α - 1))))
  have hs_pos : 0 < s := lt_min (half_pos hδ) (lt_min (by positivity) (rpow_pos_of_pos hη _))
  have hs_δ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsa_le : s * a ≤ 1 := by
    have : s ≤ 1 / a := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right this ha_pos.le).trans_eq (one_div_mul_cancel ha_pos.ne')
  have hs_pow : s ^ (2 * α - 1) ≤ η := by
    have : s ≤ η ^ (1 / (2 * α - 1)) := (min_le_right _ _).trans (min_le_right _ _)
    exact (rpow_le_rpow hs_pos.le this h2α1.le).trans_eq
      (by rw [← rpow_mul hη.le, one_div_mul_cancel h2α1.ne', rpow_one])
  have hexp_int : IntegrableOn (fun t : ℝ ↦ exp (-(s * t)) * K t) (Ioi 0) volume :=
    hK_int.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs_pos.le (mem_Ioi.mp ht).le))))
  have hdiff_eq : (∫ t in Ioi (0 : ℝ), K t) - (∫ t in Ioi (0 : ℝ), exp (-(s * t)) * K t) =
      ∫ t in Ioi (0 : ℝ), (1 - exp (-(s * t))) * K t := by
    rw [← integral_sub hK_int hexp_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have h1_sub_ge : s * a / 2 ≤ 1 - exp (-(s * a)) := by
    have hu_pos : 0 < s * a := mul_pos hs_pos ha_pos
    have hexp_inv : exp (-(s * a)) ≤ 1 / (1 + s * a) := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (s * a)])
    have hdiv_ge : s * a / 2 ≤ 1 - 1 / (1 + s * a) := by
      rw [show 1 - 1 / (1 + s * a) = s * a / (1 + s * a) by field_simp; ring]
      exact div_le_div_of_nonneg_left hu_pos.le (by positivity) (by linarith)
    linarith
  have hlow : (b - a) * ((s * a / 2) * ε) ≤
      ∫ t in Ioi (0 : ℝ), (1 - exp (-(s * t))) * K t := by
    have hsub_Ioi : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans ha_pos ht.1
    have h1_int : IntegrableOn (fun t : ℝ ↦ (1 - exp (-(s * t))) * K t) (Ioi 0) volume :=
      (hK_int.sub hexp_int).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
        measurableSet_Ioi
    have hmono1 : (∫ t in Ioc a b, (1 - exp (-(s * t))) * K t) ≤
        ∫ t in Ioi (0 : ℝ), (1 - exp (-(s * t))) * K t :=
      setIntegral_mono_set h1_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg hs_pos.le (mem_Ioi.mp ht).le)))) (h_nn t ht))
        hsub_Ioi.eventuallySubset
    have hmono2 : (∫ _ in Ioc a b, (s * a / 2) * ε) ≤
        ∫ t in Ioc a b, (1 - exp (-(s * t))) * K t := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (h1_int.mono_set hsub_Ioi) measurableSet_Ioc fun t ht ↦ ?_
      have hexp_t : 1 - exp (-(s * a)) ≤ 1 - exp (-(s * t)) :=
        sub_le_sub_left (exp_le_exp.mpr (by nlinarith [ht.1])) 1
      exact mul_le_mul (h1_sub_ge.trans hexp_t) (hK_ge t ht) hε.le
        ((by positivity : 0 ≤ s * a / 2).trans (h1_sub_ge.trans hexp_t))
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_pos.mpr hab).le, smul_eq_mul] at hmono2
    exact hmono2.trans hmono1
  have hupp : C * s ^ (2 * α) ≤ (b - a) * s * a * ε / 4 := by
    have hsplit : s ^ (2 * α) = s * s ^ (2 * α - 1) := by
      nth_rw 2 [← rpow_one s]
      rw [← rpow_add hs_pos, show 1 + (2 * α - 1) = 2 * α by ring]
    calc C * s ^ (2 * α) = C * s * s ^ (2 * α - 1) := by rw [hsplit]; ring
      _ ≤ (C + 1) * s * η :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hs_pos.le) hs_pow
            (rpow_nonneg hs_pos.le _) (mul_nonneg hC1.le hs_pos.le)
      _ = (b - a) * s * a * ε / 4 := by
          dsimp only [η]; field_simp [hC1.ne']
  have hcomb := hlow.trans (hdiff_eq ▸ (hflat s ⟨hs_pos, hs_δ⟩).trans hupp)
  have hpos_prod : 0 < (b - a) * s * a * ε :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hab) hs_pos) ha_pos) hε
  linarith

/-- For `1 / 2 < α < 1` and `0 < l₁ < l₂`, `Real.sinhRatioKernel α l₁ l₂` takes strictly negative
values on `(0, ∞)`. -/
theorem exists_sinhRatioKernel_neg {α l₁ l₂ : ℝ} (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂) :
    ∃ t > 0, sinhRatioKernel α l₁ l₂ t < 0 := by
  have hα₀ : 0 < α := by linarith
  have hl₂ : 0 < l₂ := hl₁.trans hl₁₂
  let δ : ℝ := (1 / l₂) ^ (1 / α)
  have hδ : 0 < δ := rpow_pos_of_pos (by positivity) _
  refine exists_neg_of_laplace_flat_at_zero
    (continuous_sinhRatioKernel hα₀ hα₁ hl₁.le hl₁₂)
    (integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ hl₁.le hl₁₂)
    (by rw [integral_sinhRatioKernel_Ioi hα₀ hα₁ hl₁.le hl₁₂]; positivity)
    hα (C := l₁ * l₂) (by positivity) hδ fun s hs ↦ ?_
  rw [integral_sinhRatioKernel_Ioi hα₀ hα₁ hl₁.le hl₁₂,
    laplace_sinhRatioKernel hα₀ hα₁ hl₁.le hl₁₂ hs.1]
  set w : ℝ := s ^ α
  have hw_pos : 0 < w := rpow_pos_of_pos hs.1 α
  have hl₂w_le : l₂ * w ≤ 1 := by
    have hpow : w ≤ 1 / l₂ := by
      refine (rpow_le_rpow hs.1.le hs.2.le hα₀.le).trans_eq ?_
      dsimp only [δ]; rw [← rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', rpow_one]
    exact (mul_le_mul_of_nonneg_left hpow hl₂.le).trans_eq (mul_one_div_cancel hl₂.ne')
  obtain ⟨hw₁_self, _, _⟩ := cosh_sub_one_and_sinh_sub_le (mul_pos hl₁ hw_pos).le
    ((mul_le_mul_of_nonneg_right hl₁₂.le hw_pos.le).trans hl₂w_le)
  obtain ⟨hw₂_self, _, hw₂_cube⟩ := cosh_sub_one_and_sinh_sub_le (mul_pos hl₂ hw_pos).le hl₂w_le
  have hsinh₂_pos : 0 < sinh (l₂ * w) := (mul_pos hl₂ hw_pos).trans_le hw₂_self
  have h1 : l₁ / l₂ - sinh (l₁ * w) / sinh (l₂ * w) ≤
      (l₁ / l₂) * ((sinh (l₂ * w) - l₂ * w) / sinh (l₂ * w)) := by
    have hle : l₁ * w / sinh (l₂ * w) ≤ sinh (l₁ * w) / sinh (l₂ * w) :=
      div_le_div_of_nonneg_right hw₁_self hsinh₂_pos.le
    have hid : l₁ / l₂ - l₁ * w / sinh (l₂ * w) =
        (l₁ / l₂) * ((sinh (l₂ * w) - l₂ * w) / sinh (l₂ * w)) := by
      field_simp [hl₂.ne', hsinh₂_pos.ne']
    linarith
  have h2 : (sinh (l₂ * w) - l₂ * w) / sinh (l₂ * w) ≤ (l₂ * w) ^ 2 := by
    calc (sinh (l₂ * w) - l₂ * w) / sinh (l₂ * w)
        ≤ (l₂ * w) ^ 3 / (l₂ * w) :=
          div_le_div₀ (by positivity) hw₂_cube (mul_pos hl₂ hw_pos) hw₂_self
      _ = (l₂ * w) ^ 2 := by field_simp [(mul_pos hl₂ hw_pos).ne']
  have hw_sq : w ^ 2 = s ^ (2 * α) := by
    dsimp only [w]; rw [← rpow_natCast, Nat.cast_ofNat, ← rpow_mul hs.1.le, mul_comm]
  calc l₁ / l₂ - sinh (l₁ * w) / sinh (l₂ * w)
      ≤ (l₁ / l₂) * (l₂ * w) ^ 2 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = l₁ * l₂ * s ^ (2 * α) := by rw [mul_pow, hw_sq]; field_simp [hl₂.ne']

/-- For `1 / 2 < α < 1` and `0 ≤ l₁ < l₂`, `Real.coshRatioKernel α l₁ l₂` takes strictly negative
values on `(0, ∞)`. -/
theorem exists_coshRatioKernel_neg {α l₁ l₂ : ℝ} (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    ∃ t > 0, coshRatioKernel α l₁ l₂ t < 0 := by
  have hα₀ : 0 < α := by linarith
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  let δ : ℝ := (1 / l₂) ^ (1 / α)
  have hδ : 0 < δ := rpow_pos_of_pos (by positivity) _
  refine exists_neg_of_laplace_flat_at_zero
    (continuous_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂)
    (integrableOn_coshRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂)
    (by rw [integral_coshRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂]; exact one_pos)
    hα (C := 2 * l₂ ^ 2) (by positivity) hδ fun s hs ↦ ?_
  rw [integral_coshRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂,
    laplace_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂ hs.1.le]
  set w : ℝ := s ^ α
  have hw_pos : 0 < w := rpow_pos_of_pos hs.1 α
  have hl₂w_le : l₂ * w ≤ 1 := by
    have hpow : w ≤ 1 / l₂ := by
      refine (rpow_le_rpow hs.1.le hs.2.le hα₀.le).trans_eq ?_
      dsimp only [δ]; rw [← rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', rpow_one]
    exact (mul_le_mul_of_nonneg_left hpow hl₂.le).trans_eq (mul_one_div_cancel hl₂.ne')
  obtain ⟨_, hw₂_sq, _⟩ := cosh_sub_one_and_sinh_sub_le (mul_pos hl₂ hw_pos).le hl₂w_le
  have hc₁ : 1 ≤ cosh (l₁ * w) := one_le_cosh _
  have hc₂ : 1 ≤ cosh (l₂ * w) := one_le_cosh _
  have hw_sq : w ^ 2 = s ^ (2 * α) := by
    dsimp only [w]; rw [← rpow_natCast, Nat.cast_ofNat, ← rpow_mul hs.1.le, mul_comm]
  calc 1 - cosh (l₁ * w) / cosh (l₂ * w)
      ≤ 1 - 1 / cosh (l₂ * w) :=
        sub_le_sub_left (div_le_div_of_nonneg_right hc₁ (cosh_pos _).le) 1
    _ = (cosh (l₂ * w) - 1) / cosh (l₂ * w) := by field_simp [(cosh_pos _).ne']
    _ ≤ cosh (l₂ * w) - 1 := div_le_self (by linarith) hc₂
    _ ≤ 2 * (l₂ * w) ^ 2 := hw₂_sq
    _ = 2 * l₂ ^ 2 * s ^ (2 * α) := by rw [mul_pow, hw_sq]; ring

/-- **Sharp positivity threshold for `Real.sinhRatioKernel`**: for `0 < α < 1` and `0 < l₁ < l₂`,
`sinhRatioKernel α l₁ l₂` is globally nonnegative if and only if `α ≤ 1 / 2`. -/
theorem nonneg_sinhRatioKernel_iff {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂) :
    (∀ t, 0 ≤ sinhRatioKernel α l₁ l₂ t) ↔ α ≤ 1 / 2 := by
  refine ⟨fun hnn ↦ ?_, fun hα t ↦ sinhRatioKernel_nonneg hα₀ hα hl₁.le hl₁₂ t⟩
  by_contra! hgt
  obtain ⟨t, _, ht_neg⟩ := exists_sinhRatioKernel_neg hgt hα₁ hl₁ hl₁₂
  linarith [hnn t]

/-- **Sharp positivity threshold for `Real.coshRatioKernel`**: for `0 < α < 1` and `0 ≤ l₁ < l₂`,
`coshRatioKernel α l₁ l₂` is globally nonnegative if and only if `α ≤ 1 / 2`. -/
theorem nonneg_coshRatioKernel_iff {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    (∀ t, 0 ≤ coshRatioKernel α l₁ l₂ t) ↔ α ≤ 1 / 2 := by
  refine ⟨fun hnn ↦ ?_, fun hα t ↦ coshRatioKernel_nonneg hα₀ hα hl₁ hl₁₂ t⟩
  by_contra! hgt
  obtain ⟨t, _, ht_neg⟩ := exists_coshRatioKernel_neg hgt hα₁ hl₁ hl₁₂
  linarith [hnn t]

/-! ### Section 4: Telescoping Kernel `sinhDiffCoshSinhKernel` -/

private lemma causalConv_eq_posConvolution {f g : ℝ → ℝ} (hg0 : ∀ t ≤ 0, g t = 0) :
    TauCeti.causalConv f g = posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext t
  rcases le_or_gt t 0 with ht | ht
  · rw [posConvolution_apply_of_nonpos _ _ _ _ ht, TauCeti.causalConv_def]
    have hzero : ∀ s ∈ uIcc 0 t, f (t - s) • g s = 0 := fun s hs ↦ by
      rw [uIcc_of_ge ht] at hs; simp [hg0 s hs.2]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  · rw [posConvolution_mul_eq_intervalIntegral_swap_of_nonneg f g ht.le, TauCeti.causalConv_def]
    simp [smul_eq_mul]

private lemma causalConv_of_nonpos {f g : ℝ → ℝ} (hg0 : ∀ t ≤ 0, g t = 0) {t : ℝ} (ht : t ≤ 0) :
    TauCeti.causalConv f g t = 0 := by
  rw [causalConv_eq_posConvolution hg0, posConvolution_apply_of_nonpos _ _ _ _ ht]

private lemma continuous_causalConv_of_nonpos {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hg0 : ∀ t ≤ 0, g t = 0) :
    Continuous (TauCeti.causalConv f g) := by
  have hc0 : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
  rw [causalConv_eq_posConvolution hg0, continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy x₀ 0 with hx | rfl | hx
  · refine hc0.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with x hx'
    exact posConvolution_apply_of_nonpos f g (ContinuousLinearMap.mul ℝ ℝ) volume hx'.le
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · refine hc0.continuousWithinAt.congr
        (fun x hx ↦ posConvolution_apply_of_nonpos f g (ContinuousLinearMap.mul ℝ ℝ) volume hx)
        (posConvolution_zero f g (ContinuousLinearMap.mul ℝ ℝ) volume)
    · have hc1 := continuousOn_posConvolution_Icc (T := 1) hf.continuousOn hg.continuousOn
      exact (hc1 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
  · let T : ℝ := x₀ + 1
    have hcT := continuousOn_posConvolution_Icc (T := T) hf.continuousOn hg.continuousOn
    exact hcT.continuousAt (Icc_mem_nhds hx (by dsimp [T]; linarith))

private lemma causalConv_nonneg {f g : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (hg0 : ∀ t ≤ 0, g t = 0) (t : ℝ) :
    0 ≤ TauCeti.causalConv f g t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [causalConv_of_nonpos hg0 ht]
  · rw [TauCeti.causalConv_def]
    exact intervalIntegral.integral_nonneg ht.le fun s _ ↦ mul_nonneg (hf _) (hg _)

private def HasCausalLaplace (K : ℝ → ℝ) (F : ℝ → ℝ) (c : ℝ) : Prop :=
  (∀ t ≤ 0, K t = 0) ∧ Continuous K ∧ IntegrableOn K (Ioi 0) volume ∧
    (∀ s > 0, ∫ t in Ioi (0 : ℝ), exp (-(s * t)) * K t = F s) ∧
    (∫ t in Ioi (0 : ℝ), K t = c)

private lemma HasCausalLaplace.exp_int {K F : ℝ → ℝ} {c s : ℝ} (h : HasCausalLaplace K F c)
    (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ ↦ exp (-(s * t)) * K t) (Ioi 0) volume := by
  have _ := h.2.1
  refine h.2.2.1.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (mem_Ioi.mp ht).le)))

private lemma HasCausalLaplace.congr_val {K F₁ F₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : HasCausalLaplace K F₁ c₁) (hF : ∀ s > 0, F₁ s = F₂ s) (hc : c₁ = c₂) :
    HasCausalLaplace K F₂ c₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun s hs ↦ (h.2.2.2.1 s hs).trans (hF s hs), h.2.2.2.2.trans hc⟩

private lemma HasCausalLaplace.neg {K F : ℝ → ℝ} {c : ℝ} (h : HasCausalLaplace K F c) :
    HasCausalLaplace (fun t ↦ -K t) (fun s ↦ -F s) (-c) :=
  ⟨fun t ht ↦ by simp [h.1 t ht], h.2.1.neg, h.2.2.1.neg,
    fun s hs ↦ by simp_rw [mul_neg, integral_neg, h.2.2.2.1 s hs],
    by rw [integral_neg, h.2.2.2.2]⟩

private lemma HasCausalLaplace.const_mul {K F : ℝ → ℝ} {c : ℝ} (r : ℝ)
    (h : HasCausalLaplace K F c) :
    HasCausalLaplace (fun t ↦ r * K t) (fun s ↦ r * F s) (r * c) :=
  ⟨fun t ht ↦ by simp [h.1 t ht], continuous_const.mul h.2.1, h.2.2.1.const_mul r,
    fun s hs ↦ by
      dsimp only
      rw [← h.2.2.2.1 s hs, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    by rw [integral_const_mul, h.2.2.2.2]⟩

private lemma HasCausalLaplace.add {K₁ K₂ F₁ F₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : HasCausalLaplace K₁ F₁ c₁) (h₂ : HasCausalLaplace K₂ F₂ c₂) :
    HasCausalLaplace (fun t ↦ K₁ t + K₂ t) (fun s ↦ F₁ s + F₂ s) (c₁ + c₂) :=
  ⟨fun t ht ↦ by simp [h₁.1 t ht, h₂.1 t ht], h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1,
    fun s hs ↦ by
      dsimp only
      rw [← h₁.2.2.2.1 s hs, ← h₂.2.2.2.1 s hs,
        ← integral_add (h₁.exp_int hs.le) (h₂.exp_int hs.le)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    by rw [integral_add h₁.2.2.1 h₂.2.2.1, h₁.2.2.2.2, h₂.2.2.2.2]⟩

private lemma HasCausalLaplace.causalConv {K₁ K₂ F₁ F₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : HasCausalLaplace K₁ F₁ c₁) (h₂ : HasCausalLaplace K₂ F₂ c₂) :
    HasCausalLaplace (TauCeti.causalConv K₁ K₂) (fun s ↦ F₁ s * F₂ s) (c₁ * c₂) := by
  have hmul : ∀ s ≥ (0 : ℝ),
      (∫ t in Ioi (0 : ℝ), exp (-(s * t)) * TauCeti.causalConv K₁ K₂ t) =
        (∫ t in Ioi (0 : ℝ), exp (-(s * t)) * K₁ t) *
          ∫ t in Ioi (0 : ℝ), exp (-(s * t)) * K₂ t := fun s hs ↦ by
    have hd : ∀ f, (CausalKernelMeasure.ofDensity f).density = f :=
      fun _ ↦ funext fun _ ↦ by simp
    have hm := (CausalKernelMeasure.ofDensity K₁).laplace_mul
      (CausalKernelMeasure.ofDensity K₂) (by simpa [hd] using h₁.exp_int hs)
      (by simpa [hd] using h₂.exp_int hs)
    simpa [CausalKernelMeasure.laplace_def, hd] using hm
  refine ⟨fun t ht ↦ causalConv_of_nonpos h₂.1 ht,
    continuous_causalConv_of_nonpos h₁.2.1 h₂.2.1 h₂.1, ?_, fun s hs ↦ ?_, ?_⟩
  · rw [causalConv_eq_posConvolution h₂.1]
    exact (integrable_posConvolution h₁.2.2.1 h₂.2.2.1 (ContinuousLinearMap.mul ℝ ℝ)).integrableOn
  · rw [hmul s hs.le, h₁.2.2.2.1 s hs, h₂.2.2.2.1 s hs]
  · have h0 := hmul 0 le_rfl
    simpa [h₁.2.2.2.2, h₂.2.2.2.2] using h0

private lemma hasCausalLaplace_sinhRatio {α a b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ha : 0 ≤ a) (hab : a < b) :
    HasCausalLaplace (sinhRatioKernel α a b)
      (fun s ↦ sinh (a * s ^ α) / sinh (b * s ^ α)) (a / b) :=
  ⟨fun _ ht ↦ sinhRatioKernel_of_nonpos hα₀ hα₁ ht,
    continuous_sinhRatioKernel hα₀ hα₁ ha hab,
    integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ ha hab,
    fun _ hs ↦ laplace_sinhRatioKernel hα₀ hα₁ ha hab hs,
    integral_sinhRatioKernel_Ioi hα₀ hα₁ ha hab⟩

private lemma hasCausalLaplace_coshRatio {α a b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ha : 0 ≤ a) (hab : a < b) :
    HasCausalLaplace (coshRatioKernel α a b)
      (fun s ↦ cosh (a * s ^ α) / cosh (b * s ^ α)) 1 :=
  ⟨fun _ ht ↦ coshRatioKernel_of_nonpos hα₀ hα₁ ht,
    continuous_coshRatioKernel hα₀ hα₁ ha hab,
    integrableOn_coshRatioKernel_Ioi hα₀ hα₁ ha hab,
    fun _ hs ↦ laplace_coshRatioKernel hα₀ hα₁ ha hab hs.le,
    integral_coshRatioKernel_Ioi hα₀ hα₁ ha hab⟩

private noncomputable def sinhDiffCoshSinhStep (α l₂ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, l₁, t =>
    if l₁ < l₂ then
      -TauCeti.causalConv (coshRatioKernel α 0 l₁) (sinhRatioKernel α (l₂ - l₁) l₂) t
    else if l₁ = l₂ then 0
    else if l₁ < 2 * l₂ then
      TauCeti.causalConv (coshRatioKernel α 0 l₁) (sinhRatioKernel α (l₁ - l₂) l₂) t
    else if l₁ = 2 * l₂ then
      coshRatioKernel α 0 l₁ t
    else
      coshRatioKernel α (l₁ - 2 * l₂) l₁ t +
        TauCeti.causalConv (coshRatioKernel α l₂ l₁) (sinhRatioKernel α (l₁ - 2 * l₂) l₂) t
  | n + 1, l₁, t =>
    if l₁ < 3 * l₂ then sinhDiffCoshSinhStep α l₂ 0 l₁ t
    else
      2 * coshRatioKernel α (l₁ - 2 * l₂) l₁ t +
        TauCeti.causalConv (coshRatioKernel α (l₁ - 2 * l₂) l₁)
          (sinhDiffCoshSinhStep α l₂ n (l₁ - 2 * l₂)) t

/-- Inverse Laplace kernel of
`s ↦ sinh ((l₁ - l₂) * s ^ α) / (cosh (l₁ * s ^ α) * sinh (l₂ * s ^ α))` for `0 < α < 1` and
`l₁, l₂ > 0`, constructed via iterated `(2 * l₂)`-step causal convolutions. -/
noncomputable def sinhDiffCoshSinhKernel (α l₁ l₂ t : ℝ) : ℝ :=
  if l₁ ≤ 0 ∨ l₂ ≤ 0 then 0
  else sinhDiffCoshSinhStep α l₂ ⌊l₁ / (2 * l₂)⌋₊ l₁ t

private lemma sinhDiffCoshSinhStep_hasCausalLaplace {α l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₂ : 0 < l₂) :
    ∀ (n : ℕ) {l₁ : ℝ}, 0 < l₁ → l₁ < (2 * (n : ℝ) + 3) * l₂ →
      HasCausalLaplace (sinhDiffCoshSinhStep α l₂ n l₁)
        (fun s ↦ sinh ((l₁ - l₂) * s ^ α) / (cosh (l₁ * s ^ α) * sinh (l₂ * s ^ α)))
        ((l₁ - l₂) / l₂)
  | 0, l₁, hl₁, hl₁_ub => by
    rw [Nat.cast_zero, mul_zero, zero_add] at hl₁_ub
    by_cases h1 : l₁ < l₂
    · have hfn : sinhDiffCoshSinhStep α l₂ 0 l₁ =
          fun t ↦ -TauCeti.causalConv (coshRatioKernel α 0 l₁)
            (sinhRatioKernel α (l₂ - l₁) l₂) t := funext fun t ↦ by
        rw [sinhDiffCoshSinhStep]; simp only [h1, ↓reduceIte]
      rw [hfn]
      refine ((hasCausalLaplace_coshRatio hα₀ hα₁ le_rfl hl₁).causalConv
        (hasCausalLaplace_sinhRatio hα₀ hα₁ (by linarith) (by linarith))).neg.congr_val
        (fun s _ ↦ ?_) (by ring)
      rw [zero_mul, cosh_zero, show (l₂ - l₁) * s ^ α = -((l₁ - l₂) * s ^ α) by ring,
        Real.sinh_neg]
      ring
    · by_cases h2 : l₁ = l₂
      · have hfn : sinhDiffCoshSinhStep α l₂ 0 l₁ = fun _ ↦ 0 := funext fun t ↦ by
          rw [sinhDiffCoshSinhStep]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
        rw [hfn, h2]
        exact ⟨fun _ _ ↦ rfl, continuous_const, integrableOn_zero, fun _ _ ↦ by simp, by simp⟩
      · have hl₂_lt : l₂ < l₁ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        by_cases h3 : l₁ < 2 * l₂
        · have hfn : sinhDiffCoshSinhStep α l₂ 0 l₁ =
              TauCeti.causalConv (coshRatioKernel α 0 l₁) (sinhRatioKernel α (l₁ - l₂) l₂) :=
            funext fun t ↦ by rw [sinhDiffCoshSinhStep]; simp only [h1, h2, h3, ↓reduceIte]
          rw [hfn]
          refine ((hasCausalLaplace_coshRatio hα₀ hα₁ le_rfl hl₁).causalConv
            (hasCausalLaplace_sinhRatio hα₀ hα₁ (by linarith) (by linarith))).congr_val
            (fun s _ ↦ ?_) (by ring)
          rw [zero_mul, cosh_zero]; ring
        · by_cases h4 : l₁ = 2 * l₂
          · have hfn : sinhDiffCoshSinhStep α l₂ 0 l₁ = coshRatioKernel α 0 l₁ :=
              funext fun t ↦ by
                rw [sinhDiffCoshSinhStep]; simp only [h1, h2, h3, ↓reduceIte]
                simp only [h4, ↓reduceIte]
            rw [hfn]
            refine (hasCausalLaplace_coshRatio hα₀ hα₁ le_rfl hl₁).congr_val
              (fun s hs ↦ ?_) (by rw [h4]; field_simp [hl₂.ne']; ring)
            have hne : sinh (l₂ * s ^ α) ≠ 0 :=
              (sinh_pos_iff.mpr (mul_pos hl₂ (rpow_pos_of_pos hs α))).ne'
            rw [zero_mul, cosh_zero, h4, show (2 * l₂ - l₂) * s ^ α = l₂ * s ^ α by ring]
            field_simp [hne, (cosh_pos (2 * l₂ * s ^ α)).ne']
          · have h2l_lt : 2 * l₂ < l₁ := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
            have hfn : sinhDiffCoshSinhStep α l₂ 0 l₁ =
                fun t ↦ coshRatioKernel α (l₁ - 2 * l₂) l₁ t +
                  TauCeti.causalConv (coshRatioKernel α l₂ l₁)
                    (sinhRatioKernel α (l₁ - 2 * l₂) l₂) t :=
              funext fun t ↦ by rw [sinhDiffCoshSinhStep]; simp only [h1, h2, h3, h4, ↓reduceIte]
            rw [hfn]
            refine ((hasCausalLaplace_coshRatio hα₀ hα₁ (by linarith) (by linarith)).add
              ((hasCausalLaplace_coshRatio hα₀ hα₁ hl₂.le (by linarith)).causalConv
                (hasCausalLaplace_sinhRatio hα₀ hα₁ (by linarith) (by linarith)))).congr_val
              (fun s hs ↦ ?_) (by field_simp [hl₂.ne']; ring)
            set w : ℝ := s ^ α
            have hsinh_ne : sinh (l₂ * w) ≠ 0 :=
              (sinh_pos_iff.mpr (mul_pos hl₂ (rpow_pos_of_pos hs α))).ne'
            have hcosh_ne : cosh (l₁ * w) ≠ 0 := (cosh_pos (l₁ * w)).ne'
            rw [div_mul_div_comm, div_add_div _ _ hcosh_ne (mul_ne_zero hcosh_ne hsinh_ne),
              div_eq_div_iff (mul_ne_zero hcosh_ne (mul_ne_zero hcosh_ne hsinh_ne))
                (mul_ne_zero hcosh_ne hsinh_ne),
              show (l₁ - l₂) * w = (l₁ - 2 * l₂) * w + l₂ * w by ring, sinh_add]
            ring
  | n + 1, l₁, hl₁, hl₁_ub => by
    by_cases h3l : l₁ < 3 * l₂
    · have hfn : sinhDiffCoshSinhStep α l₂ (n + 1) l₁ = sinhDiffCoshSinhStep α l₂ 0 l₁ :=
        funext fun t ↦ by conv_lhs => rw [sinhDiffCoshSinhStep]; simp only [h3l, ↓reduceIte]
      rw [hfn]
      exact sinhDiffCoshSinhStep_hasCausalLaplace hα₀ hα₁ hl₂ 0 hl₁ (by push_cast; linarith)
    · have hfn : sinhDiffCoshSinhStep α l₂ (n + 1) l₁ =
          fun t ↦ 2 * coshRatioKernel α (l₁ - 2 * l₂) l₁ t +
            TauCeti.causalConv (coshRatioKernel α (l₁ - 2 * l₂) l₁)
              (sinhDiffCoshSinhStep α l₂ n (l₁ - 2 * l₂)) t :=
        funext fun t ↦ by conv_lhs => rw [sinhDiffCoshSinhStep]; simp only [h3l, ↓reduceIte]
      rw [hfn]
      have hl₁' : 0 < l₁ - 2 * l₂ := by linarith
      have hl₁'_ub : l₁ - 2 * l₂ < (2 * (n : ℝ) + 3) * l₂ := by push_cast at hl₁_ub; linarith
      have hc := hasCausalLaplace_coshRatio hα₀ hα₁ (a := l₁ - 2 * l₂) (b := l₁)
        hl₁'.le (by linarith)
      have hrec := sinhDiffCoshSinhStep_hasCausalLaplace hα₀ hα₁ hl₂ n hl₁' hl₁'_ub
      refine ((hc.const_mul 2).add (hc.causalConv hrec)).congr_val (fun s hs ↦ ?_)
        (by field_simp [hl₂.ne']; ring)
      set w : ℝ := s ^ α
      have hsinh_ne : sinh (l₂ * w) ≠ 0 :=
        (sinh_pos_iff.mpr (mul_pos hl₂ (rpow_pos_of_pos hs α))).ne'
      have hc1 : cosh (l₁ * w) ≠ 0 := (cosh_pos _).ne'
      have hc2 : cosh ((l₁ - 2 * l₂) * w) ≠ 0 := (cosh_pos _).ne'
      rw [← mul_div_assoc, div_mul_div_comm,
        div_add_div _ _ hc1 (mul_ne_zero hc1 (mul_ne_zero hc2 hsinh_ne)),
        div_eq_div_iff (mul_ne_zero hc1 (mul_ne_zero hc1 (mul_ne_zero hc2 hsinh_ne)))
          (mul_ne_zero hc1 hsinh_ne),
        show (l₁ - 2 * l₂ - l₂) * w = (l₁ - 2 * l₂) * w - l₂ * w by ring,
        show (l₁ - l₂) * w = (l₁ - 2 * l₂) * w + l₂ * w by ring, sinh_sub, sinh_add]
      ring

private lemma sinhDiffCoshSinhKernel_eq_step {α l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    sinhDiffCoshSinhKernel α l₁ l₂ =
      sinhDiffCoshSinhStep α l₂ ⌊l₁ / (2 * l₂)⌋₊ l₁ ∧
    l₁ < (2 * (⌊l₁ / (2 * l₂)⌋₊ : ℝ) + 3) * l₂ := by
  have hcond : ¬ (l₁ ≤ 0 ∨ l₂ ≤ 0) := fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)
  refine ⟨funext fun t ↦ by simp [sinhDiffCoshSinhKernel, hcond], ?_⟩
  have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * l₂)).mp (Nat.lt_floor_add_one (l₁ / (2 * l₂)))
  linarith

/-- Vanishing on `(-∞, 0]` of `Real.sinhDiffCoshSinhKernel`. -/
@[simp]
theorem sinhDiffCoshSinhKernel_of_nonpos {α l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : t ≤ 0) :
    sinhDiffCoshSinhKernel α l₁ l₂ t = 0 := by
  by_cases h : l₁ ≤ 0 ∨ l₂ ≤ 0
  · simp [sinhDiffCoshSinhKernel, h]
  · have hl₁ : 0 < l₁ := not_le.mp fun hle ↦ h (Or.inl hle)
    have hl₂ : 0 < l₂ := not_le.mp fun hle ↦ h (Or.inr hle)
    obtain ⟨heq, hub⟩ := sinhDiffCoshSinhKernel_eq_step (α := α) hl₁ hl₂
    rw [congr_fun heq t]
    exact (sinhDiffCoshSinhStep_hasCausalLaplace hα₀ hα₁ hl₂ _ hl₁ hub).1 t ht

/-- Continuity on `ℝ` of `Real.sinhDiffCoshSinhKernel` for `0 < α < 1` and `l₁, l₂ > 0`. -/
theorem continuous_sinhDiffCoshSinhKernel {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    Continuous (sinhDiffCoshSinhKernel α l₁ l₂) := by
  obtain ⟨heq, hub⟩ := sinhDiffCoshSinhKernel_eq_step (α := α) hl₁ hl₂
  rw [heq]
  exact (sinhDiffCoshSinhStep_hasCausalLaplace hα₀ hα₁ hl₂ _ hl₁ hub).2.1

/-- Global $L^1(0, \infty)$ integrability of `Real.sinhDiffCoshSinhKernel`. -/
theorem integrableOn_sinhDiffCoshSinhKernel_Ioi {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    IntegrableOn (sinhDiffCoshSinhKernel α l₁ l₂) (Ioi 0) volume := by
  obtain ⟨heq, hub⟩ := sinhDiffCoshSinhKernel_eq_step (α := α) hl₁ hl₂
  rw [heq]
  exact (sinhDiffCoshSinhStep_hasCausalLaplace hα₀ hα₁ hl₂ _ hl₁ hub).2.2.1

/-- Real Laplace transform evaluation on `0 < s` for `Real.sinhDiffCoshSinhKernel`. -/
theorem laplace_sinhDiffCoshSinhKernel {α l₁ l₂ s : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * sinhDiffCoshSinhKernel α l₁ l₂ t =
      Real.sinh ((l₁ - l₂) * s ^ α) / (Real.cosh (l₁ * s ^ α) * Real.sinh (l₂ * s ^ α)) := by
  obtain ⟨heq, hub⟩ := sinhDiffCoshSinhKernel_eq_step (α := α) hl₁ hl₂
  rw [heq]
  exact (sinhDiffCoshSinhStep_hasCausalLaplace hα₀ hα₁ hl₂ _ hl₁ hub).2.2.2.1 s hs

/-- Global integral `∫ t in Ioi 0, Real.sinhDiffCoshSinhKernel α l₁ l₂ t = (l₁ - l₂) / l₂`. -/
theorem integral_sinhDiffCoshSinhKernel_Ioi {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    ∫ t in Ioi (0 : ℝ), sinhDiffCoshSinhKernel α l₁ l₂ t = (l₁ - l₂) / l₂ := by
  obtain ⟨heq, hub⟩ := sinhDiffCoshSinhKernel_eq_step (α := α) hl₁ hl₂
  rw [heq]
  exact (sinhDiffCoshSinhStep_hasCausalLaplace hα₀ hα₁ hl₂ _ hl₁ hub).2.2.2.2

private lemma sinhDiffCoshSinhStep_nonneg_of_le {α l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₂ : 0 < l₂) :
    ∀ (n : ℕ) {l₁ : ℝ}, l₂ ≤ l₁ → l₁ < (2 * (n : ℝ) + 3) * l₂ →
      ∀ t : ℝ, 0 ≤ sinhDiffCoshSinhStep α l₂ n l₁ t
  | 0, l₁, hl, hl₁_ub, t => by
    rw [Nat.cast_zero, mul_zero, zero_add] at hl₁_ub
    have hα₁ : α < 1 := by linarith
    have hs0 : ∀ a b u, u ≤ 0 → sinhRatioKernel α a b u = 0 :=
      fun _ _ _ hu ↦ sinhRatioKernel_of_nonpos hα₀ hα₁ hu
    have hnot_lt : ¬ l₁ < l₂ := not_lt.mpr hl
    rw [sinhDiffCoshSinhStep, ite_eq_right_iff.mpr fun h ↦ (hnot_lt h).elim]
    split_ifs with h2 h3 h4
    · exact le_rfl
    · exact causalConv_nonneg (coshRatioKernel_nonneg hα₀ hα le_rfl (by linarith))
        (sinhRatioKernel_nonneg hα₀ hα (by linarith) (by linarith)) (hs0 _ _) t
    · exact coshRatioKernel_nonneg hα₀ hα le_rfl (by linarith) t
    · have h2l_lt : 2 * l₂ < l₁ := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
      exact add_nonneg (coshRatioKernel_nonneg hα₀ hα (by linarith) (by linarith) t)
        (causalConv_nonneg (coshRatioKernel_nonneg hα₀ hα hl₂.le (by linarith))
          (sinhRatioKernel_nonneg hα₀ hα (by linarith) (by linarith)) (hs0 _ _) t)
  | n + 1, l₁, hl, hl₁_ub, t => by
    have hα₁ : α < 1 := by linarith
    rw [sinhDiffCoshSinhStep]
    split_ifs with h3l
    · exact sinhDiffCoshSinhStep_nonneg_of_le hα₀ hα hl₂ 0 hl (by simpa using h3l) t
    · have hl' : l₂ ≤ l₁ - 2 * l₂ := by linarith
      have hub' : l₁ - 2 * l₂ < (2 * (n : ℝ) + 3) * l₂ := by push_cast at hl₁_ub; linarith
      have hc_nn := coshRatioKernel_nonneg hα₀ hα (by linarith : 0 ≤ l₁ - 2 * l₂) (by linarith)
      have hrec0 := (sinhDiffCoshSinhStep_hasCausalLaplace hα₀ hα₁ hl₂ n
        (hl₂.trans_le hl') hub').1
      exact add_nonneg (mul_nonneg two_pos.le (hc_nn t))
        (causalConv_nonneg hc_nn (sinhDiffCoshSinhStep_nonneg_of_le hα₀ hα hl₂ n hl' hub')
          hrec0 t)

/-- Nonnegativity of `Real.sinhDiffCoshSinhKernel α l₁ l₂ t` when `0 < α ≤ 1 / 2` and
`0 < l₂ ≤ l₁`. -/
theorem sinhDiffCoshSinhKernel_nonneg_of_le {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) (t : ℝ) :
    0 ≤ sinhDiffCoshSinhKernel α l₁ l₂ t := by
  obtain ⟨heq, hub⟩ := sinhDiffCoshSinhKernel_eq_step (α := α) (hl₂.trans_le hl) hl₂
  rw [heq]
  exact sinhDiffCoshSinhStep_nonneg_of_le hα₀ hα hl₂ _ hl hub t

/-- Nonpositivity of `Real.sinhDiffCoshSinhKernel α l₁ l₂ t` when `0 < α ≤ 1 / 2` and
`0 < l₁ ≤ l₂`. -/
theorem sinhDiffCoshSinhKernel_nonpos_of_le {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₁ : 0 < l₁) (hl : l₁ ≤ l₂) (t : ℝ) :
    sinhDiffCoshSinhKernel α l₁ l₂ t ≤ 0 := by
  have hl₂ : 0 < l₂ := hl₁.trans_le hl
  have hα₁ : α < 1 := by linarith
  obtain ⟨heq, _⟩ := sinhDiffCoshSinhKernel_eq_step (α := α) hl₁ hl₂
  have hfl : ⌊l₁ / (2 * l₂)⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [heq, hfl, sinhDiffCoshSinhStep]
  split_ifs with hlt heq_l
  · exact neg_nonpos.mpr (causalConv_nonneg (coshRatioKernel_nonneg hα₀ hα le_rfl hl₁)
      (sinhRatioKernel_nonneg hα₀ hα (by linarith) (by linarith))
      (fun _ hu ↦ sinhRatioKernel_of_nonpos hα₀ hα₁ hu) t)
  · exact le_rfl
  all_goals exfalso; exact heq_l (le_antisymm hl (not_lt.mp hlt))

/-- Sharp finite-horizon $L^1(0, t]$ variation bound for `Real.sinhDiffCoshSinhKernel` in the
subordination regime `0 < α ≤ 1 / 2`. -/
theorem integral_abs_sinhDiffCoshSinhKernel_Ioc_le {α l₁ l₂ t : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ 1 / 2) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (ht : 0 ≤ t) :
    ∫ τ in Ioc (0 : ℝ) t, |sinhDiffCoshSinhKernel α l₁ l₂ τ| ≤ |l₁ - l₂| / l₂ := by
  have hα₁ : α < 1 := by linarith
  have hint := integrableOn_sinhDiffCoshSinhKernel_Ioi hα₀ hα₁ hl₁ hl₂
  have heval := integral_sinhDiffCoshSinhKernel_Ioi hα₀ hα₁ hl₁ hl₂
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [div_nonneg (abs_nonneg _) hl₂.le]
  · rcases le_total l₂ l₁ with hl | hl
    · have hnn : ∀ τ, 0 ≤ sinhDiffCoshSinhKernel α l₁ l₂ τ :=
        sinhDiffCoshSinhKernel_nonneg_of_le hα₀ hα hl₂ hl
      have habs : (∫ τ in Ioc (0 : ℝ) t, |sinhDiffCoshSinhKernel α l₁ l₂ τ|) =
          ∫ τ in Ioc (0 : ℝ) t, sinhDiffCoshSinhKernel α l₁ l₂ τ :=
        setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ abs_of_nonneg (hnn τ)
      rw [habs, abs_of_nonneg (sub_nonneg.mpr hl), ← heval]
      exact setIntegral_mono_set hint (ae_of_all _ hnn) Ioc_subset_Ioi_self.eventuallySubset
    · have hnp : ∀ τ, sinhDiffCoshSinhKernel α l₁ l₂ τ ≤ 0 :=
        sinhDiffCoshSinhKernel_nonpos_of_le hα₀ hα hl₁ hl
      have habs : (∫ τ in Ioc (0 : ℝ) t, |sinhDiffCoshSinhKernel α l₁ l₂ τ|) =
          ∫ τ in Ioc (0 : ℝ) t, -sinhDiffCoshSinhKernel α l₁ l₂ τ :=
        setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ abs_of_nonpos (hnp τ)
      rw [habs, abs_of_nonpos (sub_nonpos.mpr hl)]
      refine (setIntegral_mono_set hint.neg (ae_of_all _ fun τ ↦ neg_nonneg.mpr (hnp τ))
        Ioc_subset_Ioi_self.eventuallySubset).trans_eq ?_
      rw [Pi.neg_def, integral_neg, heval, neg_div]

end Real

end
